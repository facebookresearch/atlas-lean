# MASYU is NP-complete

The decision problem MASYU belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MASYU belongs to NP](masyu-mem-np.md), and [SAT reduces to MASYU](sat-dec-poly-many-one-red-masyu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Masyu Dec](masyu-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MASYU belongs to NP](masyu-mem-np.md)
- [SAT reduces to MASYU](sat-dec-poly-many-one-red-masyu.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- MIT Hardness Group, J. Brunner, L. Chung, E. D. Demaine, D. Hendrickson and A. Tockman, "ASP-Completeness of Hamiltonicity in Grid Graphs, with Applications to Loop Puzzles", Fun with Algorithms (FUN 2024), LIPIcs, doi:10.4230/LIPIcs.FUN.2024.23, Section 1 (an ASP-complete problem has an NP-complete decision version) and Section 6.3.1 (Masyu is ASP-complete).
- E. Friedman, "Pearl puzzles are NP-complete", manuscript, Stetson University (2002), https://erich-friedman.github.io/papers/pearl/pearl.html.
- H. Tang, "A framework for loop and path puzzle satisfiability NP-hardness results", arXiv:2202.02046 (2022), Section 3.2.
