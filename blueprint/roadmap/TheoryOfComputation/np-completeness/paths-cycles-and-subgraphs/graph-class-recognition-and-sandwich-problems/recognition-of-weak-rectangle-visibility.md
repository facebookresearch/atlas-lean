# RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS is NP-complete

The decision problem [RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS](weak-rectangle-visibility-recognition-de.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS belongs to NP](weak-rectangle-visibility-recognition-me.md), and [SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS](sat-dec-poly-many-one-red-weak-rectangle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Weak Rectangle Visibility Recognition Dec](weak-rectangle-visibility-recognition-de.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS belongs to NP](weak-rectangle-visibility-recognition-me.md)
- [SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS](sat-dec-poly-many-one-red-weak-rectangle.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Shermer (1996), Theorem 4.5 and Section 5.
