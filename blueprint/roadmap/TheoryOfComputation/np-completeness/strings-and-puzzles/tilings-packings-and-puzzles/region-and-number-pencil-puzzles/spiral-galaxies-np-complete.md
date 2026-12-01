# SPIRAL GALAXIES (TENTAI SHOW) is NP-complete

The decision problem SPIRAL GALAXIES (TENTAI SHOW) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SPIRAL GALAXIES (TENTAI SHOW) belongs to NP](spiral-galaxies-mem-np.md), and [SAT reduces to SPIRAL GALAXIES (TENTAI SHOW)](sat-dec-poly-many-one-red-spiral-galaxie.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Spiral Galaxies Dec](spiral-galaxies-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SPIRAL GALAXIES (TENTAI SHOW) belongs to NP](spiral-galaxies-mem-np.md)
- [SAT reduces to SPIRAL GALAXIES (TENTAI SHOW)](sat-dec-poly-many-one-red-spiral-galaxie.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Friedman, "Spiral Galaxies Puzzles are NP-complete", manuscript, Stetson University (2002), https://erich-friedman.github.io/papers/spiral.pdf.
- E. D. Demaine, M. Löffler and C. Schmidt, "Rectangular Spiral Galaxies are still hard", Computational Geometry 110 (2023), 101949, doi:10.1016/j.comgeo.2022.101949 (Section 1.1 for the definition below).
