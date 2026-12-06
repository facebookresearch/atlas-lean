# Path incidence on a top-cut is a routing

Let `tail head : E → V` be an arc network on a
finite arc type with decidable equality, `ord : V → ℕ` a vertex numbering with
`ord (tail e) < ord (head e)` for every arc `e`, `f : E → ℕ` a flow with `0 < f e` for every arc
`e`, and `(p, w)` a flow decomposition of `f` into `k` walks from `s` to `t`. If
`ord s < i ≤ ord t`, then some routing `g` of `k` paths out of `{v | ord v < i}` has `g j` on the
walk `p j` for every `j`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), proof of Lemma 3, reverse direction.
