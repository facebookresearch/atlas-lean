# NURIKABE is NP-complete

The decision problem NURIKABE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NURIKABE belongs to NP](nurikabe-mem-np.md), and [SAT reduces to NURIKABE](sat-dec-poly-many-one-red-nurikabe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Nurikabe Dec](nurikabe-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NURIKABE belongs to NP](nurikabe-mem-np.md)
- [SAT reduces to NURIKABE](sat-dec-poly-many-one-red-nurikabe.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Holzer, A. Klein and M. Kutrib, "On the NP-completeness of the NURIKABE pencil puzzle and variants thereof", Proceedings of the 3rd International Conference on Fun with Algorithms (FUN 2004) (rules 1-4 and Theorem 1).
- M. Holzer, A. Klein, M. Kutrib and O. Ruepp, "Computational complexity of NURIKABE", Fundamenta Informaticae 110(1-4) (2011), 159-174, doi:10.3233/FI-2011-534; first proved by B. McPhail, "The complexity of puzzles: NP-completeness results for Nurikabe and Minesweeper", BA thesis, Reed College (2003).
