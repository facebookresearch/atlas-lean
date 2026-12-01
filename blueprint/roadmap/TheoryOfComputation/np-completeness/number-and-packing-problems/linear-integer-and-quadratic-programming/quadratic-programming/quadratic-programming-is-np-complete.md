# QUADRATIC PROGRAMMING is NP-complete

The decision problem [QUADRATIC PROGRAMMING](quadratic-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC PROGRAMMING belongs to NP](quadratic-programming-mem-np.md), and [SAT reduces to QUADRATIC PROGRAMMING](sat-dec-poly-many-one-red-quadratic-prog.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Programming Dec](quadratic-programming-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [QUADRATIC PROGRAMMING belongs to NP](quadratic-programming-mem-np.md)
- [SAT reduces to QUADRATIC PROGRAMMING](sat-dec-poly-many-one-red-quadratic-prog.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP2]; Sahni (1974); Vavasis (1990).
