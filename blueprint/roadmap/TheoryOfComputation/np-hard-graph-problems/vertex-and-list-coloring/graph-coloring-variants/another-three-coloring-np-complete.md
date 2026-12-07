# ANOTHER 3-COLORING is NP-complete

The decision problem ANOTHER 3-COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ANOTHER 3-COLORING belongs to NP](another-three-coloring-mem-np.md), and [3-COLOR reduces to ANOTHER 3-COLORING](col3-dec-poly-many-one-red-another-three.md), a reduction in the direction from 3-COLOR to this problem. Since 3-COLOR is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ANOTHER 3-COLORING as a decision problem](another-three-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ANOTHER 3-COLORING belongs to NP](another-three-coloring-mem-np.md)
- [3-COLOR reduces to ANOTHER 3-COLORING](col3-dec-poly-many-one-red-another-three.md)
- [3-COLOR is NP-complete](../graph-3-coloring/part-09/col3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. P. Dailey, "Uniqueness of colorability and colorability of planar 4-regular graphs are NP-complete", Discrete Mathematics 30(3) (1980), 289-293, doi:10.1016/0012-365X(80)90236-8.
- Shalu M. A. and C. Antony, "Hardness transitions and uniqueness of acyclic colouring", Discrete Applied Mathematics 345 (2024), 77-98, doi:10.1016/j.dam.2023.11.030, Section 1.4.
