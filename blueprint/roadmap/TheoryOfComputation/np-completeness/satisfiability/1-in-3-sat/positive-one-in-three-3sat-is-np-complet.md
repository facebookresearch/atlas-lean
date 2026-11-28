# POSITIVE ONE-IN-THREE 3SAT is NP-complete

The decision problem [POSITIVE ONE-IN-THREE 3SAT](positive-one-in-three-sat-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POSITIVE ONE-IN-THREE 3SAT belongs to NP](positive-one-in-three-sat-mem-np.md), and [SAT reduces to POSITIVE ONE-IN-THREE 3SAT](sat-dec-poly-many-one-red-positive-one-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Positive One In Three Sat Dec](positive-one-in-three-sat-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POSITIVE ONE-IN-THREE 3SAT belongs to NP](positive-one-in-three-sat-mem-np.md)
- [SAT reduces to POSITIVE ONE-IN-THREE 3SAT](sat-dec-poly-many-one-red-positive-one-i.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO4]; Schaefer (1978).
