# A decomposition into `k` paths puts at most `k` arcs on each top-cut

Let
`tail head : E → V` be an arc network on a finite arc type with decidable equality,
`ord : V → ℕ` a vertex numbering with `ord (tail e) < ord (head e)` for every arc `e`,
`f : E → ℕ` a flow with `0 < f e` for every arc `e`, and `(p, w)` a flow decomposition of `f` into
`k` walks from `s` to `t`. If `ord s < i ≤ ord t`, then `topCut tail head ord i` has at most `k`
arcs.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), proof of Lemma 4 (a routing of `k` paths requires every top-cut to have at most `k` arcs) and Section 4.1 (the largest top-cut is a lower bound on `k`).
