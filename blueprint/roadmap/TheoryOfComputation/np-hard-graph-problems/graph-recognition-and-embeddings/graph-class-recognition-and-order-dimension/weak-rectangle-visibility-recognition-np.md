# RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS is NP-complete

The decision problem RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS belongs to NP](part-02/weak-rectangle-visibility-recognition-me.md), and [SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS](part-02/sat-dec-poly-many-one-red-weak-rectangle.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Weak Rectangle Visibility Recognition Dec](weak-rectangle-visibility-recognition-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS belongs to NP](part-02/weak-rectangle-visibility-recognition-me.md)
- [SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS](part-02/sat-dec-poly-many-one-red-weak-rectangle.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. C. Shermer, "On rectangle visibility graphs III. External visibility and complexity", in Proceedings of the 8th Canadian Conference on Computational Geometry (CCCG 1996), Carleton University Press (1996), 234-239, doi:10.1515/9780773591134-041 (Section 1: the definitions of bands of visibility, rectangle visibility graphs and weak rectangle visibility graphs used below; Section 4, Theorem 4.5, "RVG Recognition is NP-complete", and Section 5: "RVG Recognition is NP-complete, for weak, collinear, or noncollinear RVGs").
