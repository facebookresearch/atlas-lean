# GRAPH MINOR TESTING is NP-complete

The decision problem GRAPH MINOR TESTING belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH MINOR TESTING belongs to NP](graph-minor-testing-mem-np.md), and [SAT reduces to GRAPH MINOR TESTING](sat-dec-poly-many-one-red-graph-minor-te.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH MINOR TESTING as a decision problem](graph-minor-testing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH MINOR TESTING belongs to NP](graph-minor-testing-mem-np.md)
- [SAT reduces to GRAPH MINOR TESTING](sat-dec-poly-many-one-red-graph-minor-te.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Matoušek and R. Thomas, "On the complexity of finding iso- and other morphisms for partial k-trees", Discrete Mathematics 108 (1992), 343-364, doi:10.1016/0012-365X(92)90687-B (minor containment is NP-complete, even for trees of bounded diameter).
- T. Gima, S. Kumabe, K. Kurita, Y. Okada and Y. Otachi, "Dichotomies for tree minor containment with structural parameters", in *WALCOM: Algorithms and Computation*, Lecture Notes in Computer Science 14549, Springer (2024), 392-405, doi:10.1007/978-981-97-0566-5_28 (Section 1.2 records the result of Matoušek and Thomas; arXiv:2311.03225).
