import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

namespace Dyadic
open Polynomial Nat multiplicity

def ones (m : ℕ) := (Nat.digits 2 m).sum

lemma twice (n : ℕ) : ones (2*n) = ones n := by
  by_cases h : n = 0
  · simp [h]
  have g := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr h)
  simp at g
  simp [ones,g]

lemma single (k : ℕ) : ones (2^k) = 1 := by
  induction k with
  | zero => simp [ones]
  | succ k ih => rw [pow_succ',twice,ih]

lemma fact (n : ℕ) : multiplicity 2 n.factorial = ((n - ones n : ℕ) : PartENat) := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n:=n) Nat.prime_two
  rw [show 2 - 1 = (1 : ℕ) by decide,one_mul] at h
  unfold ones
  rw [← h,PartENat.natCast_get]

lemma carries (n k : ℕ) :
    ∃ v : ℕ, multiplicity 2 ((n+k).choose k) = v ∧
      v + ones (n+k) = ones n + ones k := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n+k by omega)
  rw [Nat.add_sub_cancel] at h
  have g := congrArg (fun t : ℕ => multiplicity 2 t) h
  dsimp only at g
  have fin : multiplicity.Finite 2 ((n+k).choose k) :=
    finite_nat_iff.mpr ⟨by decide, Nat.choose_pos (by omega)⟩
  let v := (multiplicity 2 ((n+k).choose k)).get fin
  have hv : multiplicity 2 ((n+k).choose k) = v := (PartENat.natCast_get fin).symm
  rw [prime_two.multiplicity_mul,prime_two.multiplicity_mul,hv,fact,fact,fact,
    ← Nat.cast_add,← Nat.cast_add] at g
  have e := PartENat.coe_le_coe.mp g.le
  have e' := PartENat.coe_le_coe.mp g.ge
  have b (i : ℕ) : ones i ≤ i := digit_sum_le 2 i
  refine ⟨v,hv,?_⟩
  have := b (n+k)
  have := b n
  have := b k
  omega

lemma bump (n k : ℕ) : ones (n+2^k) ≤ ones n + 1 := by
  obtain ⟨v,_,h⟩ := carries n (2^k)
  rw [single] at h
  omega

def Exact (a : ℤ) (s : ℕ) : Prop := (2:ℤ)^s ∣ a ∧ ¬(2:ℤ)^(s+1) ∣ a

lemma central (n : ℕ) : Exact ((2*n).choose n : ℤ) (ones n) := by
  obtain ⟨v,h,e⟩ := carries n n
  rw [← two_mul,twice] at e
  rw [← two_mul,show v = ones n by omega] at h
  have g := multiplicity.Int.natCast_multiplicity 2 ((2*n).choose n)
  rw [h] at g
  norm_num at g
  unfold Exact
  rw [pow_dvd_iff_le_multiplicity,pow_dvd_iff_le_multiplicity,g,PartENat.coe_le_coe,
    PartENat.coe_le_coe]
  omega


lemma correction {a : ℤ} {i j : ℕ} (h : Exact a i) (le : j ≤ i+1) :
    (2:ℤ)^(j+1) ∣ 4*a := by
  apply dvd_trans (pow_dvd_pow (2:ℤ) (show j+1 ≤ 2+i by omega))
  rw [pow_add,show (2:ℤ)^2 = 4 by decide]
  exact mul_dvd_mul_left _ h.1

lemma adjust {a b c : ℤ} {j : ℕ} (h : Exact a j)
    (hb : (2:ℤ)^(j+1) ∣ b) (hc : (2:ℤ)^(j+1) ∣ c) : Exact (a-b+c) j := by
  have d := pow_dvd_pow (2:ℤ) (show j ≤ j+1 by omega)
  refine ⟨dvd_add (dvd_sub h.1 (dvd_trans d hb)) (dvd_trans d hc),?_⟩
  intro u
  apply h.2
  simpa using dvd_add (dvd_sub u hc) hb

noncomputable def tile (d : ℕ) : ℤ[X] := (X^d+1)^2
def Good (P : ℤ[X]) (m : ℕ) : Prop :=
  ∀ t : ℕ, Exact ((P*(X+1)^(2*t)).coeff (m+t)) (ones (m+t))

lemma start : Good 1 0 := by
  intro t
  simpa [coeff_X_add_one_pow] using central t

lemma double (d m : ℕ) (R : ℤ[X]) :
    (R*tile (2*d)).coeff (m+2*d) =
    (R*tile d*tile d).coeff (m+2*d) -
      4*(R*tile d).coeff (m+d) + 4*R.coeff m := by
  have e : R*tile (2*d) = R*tile d*tile d -
      C 4 * (X^d * (R*tile d)) + C 4 * (X^(2*d)*R) := by
    unfold tile
    rw [pow_mul',map_ofNat]
    ring
  rw [e,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul R (2*d) m,
    show m+2*d = m+d+d by omega,coeff_X_pow_mul]

theorem lift_tile (k : ℕ) (P : ℤ[X]) (m : ℕ) (h : Good P m) :
    Good (P*tile (2^k)) (m+2^k) := by
  induction k generalizing P m with
  | zero =>
    intro t
    rw [pow_zero, tile,pow_one,mul_assoc,← pow_add,show 2+2*t = 2*(1+t) by omega,
      Nat.add_assoc]
    exact h _
  | succ k ih =>
    have a := ih P m h
    have b := ih _ _ a
    intro t
    specialize b t
    specialize a t
    specialize h t
    rw [pow_succ',mul_right_comm,show m+2*2^k+t = m+t+2*2^k by omega,double]
    rw [mul_right_comm,show m+2^k+t = m+t+2^k by omega] at a
    rw [mul_right_comm,mul_right_comm P,show m+2^k+2^k+t = m+t+2*2^k by omega] at b
    apply adjust b
    · exact correction a (by simpa [two_mul,← Nat.add_assoc] using bump (m+t+2^k) k)
    · exact correction h (by simpa [pow_succ'] using bump (m+t) (k+1))

#print axioms Dyadic.lift_tile

open Finset

noncomputable def block (r : ℕ) : ℤ[X] := ∑ i ∈ range (2^r), X^i

lemma step (r : ℕ) : block (r+1) = block r * (X^(2^r)+1) := by
  unfold block
  rw [pow_succ',two_mul,sum_range_add,mul_add,mul_one,sum_mul,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm,pow_add]

lemma lift_block (r : ℕ) (P : ℤ[X]) (m : ℕ) (h : Good P m) :
    Good (P * (block r)^2) (m+(2^r-1)) := by
  induction r with
  | zero => simpa [block] using h
  | succ r ih =>
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    rw [step,mul_pow,← mul_assoc,pow_succ',show m+(2*2^r-1) = m+(2^r-1)+2^r by omega]
    exact lift_tile r _ _ ih

theorem mixed (rs : List ℕ) :
    let d := (rs.map (fun r => 2^r-1 : ℕ → ℕ)).sum
    Exact (((rs.map block).prod ^ 2).coeff d) (ones d) := by
  have h : Good ((rs.map block).prod ^ 2) (rs.map (fun r => 2^r-1 : ℕ → ℕ)).sum := by
    induction rs with
    | nil => simpa using start
    | cons r rs ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,mul_pow,mul_comm,Nat.add_comm]
      exact lift_block r _ _ ih
  simpa using h 0

theorem uniform (r n : ℕ) :
    Exact (((∑ i ∈ range (2^r), (X:ℤ[X])^i)^(2*n)).coeff ((2^r-1)*n))
      ((Nat.digits 2 ((2^r-1)*n)).sum) := by
  have h : Good ((block r)^(2*n)) ((2^r-1)*n) := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,Nat.mul_succ]
      exact lift_block r _ _ ih
  simpa [block,ones] using h 0

theorem A402341 (n : ℕ) :
    Exact (((∑ i ∈ range 16, (X:ℤ[X])^i)^(2*n)).coeff (15*n))
      ((Nat.digits 2 (15*n)).sum) := uniform 4 n

#print axioms Dyadic.mixed
#print axioms Dyadic.uniform
#print axioms Dyadic.A402341

theorem arbitrary_steps (ks : List ℕ) :
    let d := (ks.map (fun k => 2^k : ℕ → ℕ)).sum
    Exact (((ks.map (fun k => (X:ℤ[X])^(2^k : ℕ)+1)).prod ^ 2).coeff d) (ones d) := by
  have h : Good ((ks.map (fun k => (X:ℤ[X])^(2^k : ℕ)+1)).prod ^ 2)
      (ks.map (fun k => 2^k : ℕ → ℕ)).sum := by
    induction ks with
    | nil => simpa using start
    | cons k ks ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,mul_pow,mul_comm,Nat.add_comm]
      exact lift_tile k _ _ ih
  simpa using h 0

#print axioms Dyadic.arbitrary_steps
end Dyadic
