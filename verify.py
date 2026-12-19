from itertools import combinations_with_replacement

def check(steps):
    p = [1]
    for d in steps:
        p = [x+y for x,y in zip(p+[0]*d,[0]*d+p)]
    a = sum(x*y for x,y in zip(p,reversed(p)))
    assert (a & -a) == 1 << sum(steps).bit_count()
    return a

count = 0
for size in range(9):
    for steps in combinations_with_replacement([1,2,4,8,16,32],size):
        check(steps)
        count += 1
print(count, "step multisets")
print([check([1,2,4,8]*n) for n in range(10)])
