# Exact binary valuation for products with arbitrary power-of-two steps

AI-assisted Lean proof. No priority claim. The original width-16 case [OEIS A402341](https://oeis.org/A402341) already has a [public Lean proof](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/BinomialBases/HussainA402341CentralCoefficientValuation.html). This file proves a more general statement than the theorem stated on that page.

Choose any finite list of powers of two d₁,…,dₖ, allowing repetitions and the empty list. Set D = Σ dᵢ. In the polynomial

    ∏ᵢ (1 + X^dᵢ)²

the coefficient of X^D is divisible by precisely 2^s, where s is the number of ones in the binary expansion of D. Precisely means divisible by 2^s and not divisible by 2^(s+1). This is Dyadic.arbitrary_steps. The theorem takes the exponents of the powers of two as input.

Dyadic.mixed replaces each binomial by a geometric sum of length 2^r, where the lengths can differ. Here D = Σ(2^r−1). Dyadic.uniform treats n copies of one such block. Dyadic.A402341 takes r = 4 so that the exponent is 2n and the central degree is 15n.

## Argument

Keep an invariant that the valuation formula survives adjoining any number of extra pairs of unit steps. For the empty list this is the central binomial identity obtained from Legendre’s formula. Adding a unit step pair consumes one extra pair in the invariant. For the induction from d to 2d use

    (1+X^(2d))² = (1+X^d)⁴ − 4X^d(1+X^d)² + 4X^(2d).

If the old center including extra unit pairs is m, the three terms use old centers m+2d, m+d and m respectively after removing their monomial shifts. Adding either d or 2d increases the binary digit sum by at most one. Thus the two corrections each have at least one more factor of two than the leading term. The invariant follows. Factoring geometric sums into binomials gives the mixed widths.

## Reproduction

Use Lean 4.12.0 and Mathlib 809c3fb3b5c8f5d7dace56e200b426187516535a. From the Mathlib checkout run lake env lean -DwarningAsError=true ../A402341/Dyadic.lean. See audit.txt. The separate Python check enumerates small multisets and prints the first ten even-indexed coefficients for the original problem.
## Check from a fresh clone

With Git, elan and the pinned Lean toolchain available, run these commands from the repository root.

    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true Dyadic.lean

The five axiom reports in [audit.txt](audit.txt) use only propext, Classical.choice and Quot.sound. The optional command ''python verify.py'' (Python 3.10 or later) checks 3,003 small multisets. The general result follows from [Dyadic.lean](Dyadic.lean).

For example, the steps 1, 1 and 4 give D = 6. The central coefficient of (1 + X)^4 (1 + X^4)^2 is 12, divisible by 4 but not by 8. The two ones in the binary expansion 110 predict exactly this exponent.
