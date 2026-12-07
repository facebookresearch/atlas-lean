# FLIP DISTANCE OF POINT-SET TRIANGULATIONS is NP-complete

The decision problem FLIP DISTANCE OF POINT-SET TRIANGULATIONS belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FLIP DISTANCE OF POINT-SET TRIANGULATIONS belongs to NP](flip-distance-point-set-triangulation-me.md), and [SAT reduces to FLIP DISTANCE OF POINT-SET TRIANGULATIONS](sat-dec-poly-many-one-red-flip-distance.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FLIP DISTANCE OF POINT-SET TRIANGULATIONS as a decision problem](flip-distance-point-set-triangulation-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FLIP DISTANCE OF POINT-SET TRIANGULATIONS belongs to NP](flip-distance-point-set-triangulation-me.md)
- [SAT reduces to FLIP DISTANCE OF POINT-SET TRIANGULATIONS](sat-dec-poly-many-one-red-flip-distance.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Lubiw and V. Pathak, "Flip distance between two triangulations of a point set is NP-complete", Computational Geometry 49 (2015), 17-23, doi:10.1016/j.comgeo.2014.11.001 (Theorem 2).
- A. Pilz, "Flip distance between triangulations of a planar point set is APX-hard", Computational Geometry 47 (2014), 589-604, doi:10.1016/j.comgeo.2014.01.001 (Lemmas 9 and 10, point sets in general position).
