# RECTANGULAR SPIRAL GALAXIES is NP-complete

The decision problem RECTANGULAR SPIRAL GALAXIES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECTANGULAR SPIRAL GALAXIES belongs to NP](rectangular-spiral-galaxies-mem-np.md), and [SAT reduces to RECTANGULAR SPIRAL GALAXIES](sat-dec-poly-many-one-red-rectangular-sp.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rectangular Spiral Galaxies Dec](rectangular-spiral-galaxies-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECTANGULAR SPIRAL GALAXIES belongs to NP](rectangular-spiral-galaxies-mem-np.md)
- [SAT reduces to RECTANGULAR SPIRAL GALAXIES](sat-dec-poly-many-one-red-rectangular-sp.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. D. Demaine, M. Löffler and C. Schmidt, "Rectangular Spiral Galaxies are still hard", Computational Geometry 110 (2023), 101949, doi:10.1016/j.comgeo.2022.101949, Section 1 (Rectangular Galaxies) and Theorem 2.
