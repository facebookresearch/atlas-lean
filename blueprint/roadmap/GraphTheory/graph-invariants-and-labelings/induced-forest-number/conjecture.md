# The Albertson–Berman conjecture, as a statement

The Albertson–Berman conjecture
(M. O. Albertson and D. M. Berman, 1979): every planar simple graph on `n` vertices has an induced
forest with at least `n / 2` vertices, planarity meaning a straight-line drawing in the plane with
distinct points for distinct vertices and no two edges meeting except at common endpoints (for
finite graphs equivalent to planarity by Fáry's theorem).

As of 7 December 2026, the Lean statement `conjecture_refuted`, the negation of this statement, is
proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom
check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit
d24183892a69db8c643952f7d335601c241eb883). Its proof uses the counterexample reported in the
unrefereed preprint arXiv:2608.17350v1 (submitted 18 August 2026) by Heejae Jung.

## Sources

- Open Problem Garden, Large induced forest in a planar graph (node 46634), https://www.openproblemgarden.org/op/large_induced_forest_in_a_planar_graph.
