# 3-DIMENSIONAL ASSIGNMENT is NP-complete

The decision problem [3-DIMENSIONAL ASSIGNMENT](three-dimensional-assignment-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-DIMENSIONAL ASSIGNMENT belongs to NP](three-dimensional-assignment-mem-np.md), and [SAT reduces to 3-DIMENSIONAL ASSIGNMENT](sat-dec-poly-many-one-red-three-dimensio-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Three Dimensional Assignment Dec](three-dimensional-assignment-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-DIMENSIONAL ASSIGNMENT belongs to NP](three-dimensional-assignment-mem-np.md)
- [SAT reduces to 3-DIMENSIONAL ASSIGNMENT](sat-dec-poly-many-one-red-three-dimensio-2.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), entry MINIMUM 3-DIMENSIONAL ASSIGNMENT (weighted version of 3-DIMENSIONAL MATCHING).
- Y. Crama and F. C. R. Spieksma, "Approximation algorithms for three-dimensional assignment problems with triangle inequalities", European Journal of Operational Research 60 (1992), 273-279, doi:10.1016/0377-2217(92)90078-N.
- R. M. Karp, "Reducibility among combinatorial problems", Complexity of Computer Computations, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (3-DIMENSIONAL MATCHING).
