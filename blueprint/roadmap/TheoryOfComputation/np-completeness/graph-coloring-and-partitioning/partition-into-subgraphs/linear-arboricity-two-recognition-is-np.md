# LINEAR ARBORICITY TWO RECOGNITION is NP-complete

The decision problem [LINEAR ARBORICITY TWO RECOGNITION](linear-arboricity-two-recognition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LINEAR ARBORICITY TWO RECOGNITION belongs to NP](linear-arboricity-two-recognition-mem-np.md), and [SAT reduces to LINEAR ARBORICITY TWO RECOGNITION](sat-dec-poly-many-one-red-linear-arboric.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Linear Arboricity Two Recognition Dec](linear-arboricity-two-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LINEAR ARBORICITY TWO RECOGNITION belongs to NP](linear-arboricity-two-recognition-mem-np.md)
- [SAT reduces to LINEAR ARBORICITY TWO RECOGNITION](sat-dec-poly-many-one-red-linear-arboric.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Shermer (1996), Theorem 3.1; Péroche (1982), Théorème 4; ISGCI, class `gc_733`.
