# Flow decompositions with natural-number arc identities

Let `tail head : E → V` be an arc
network with decidable equality on arcs, `s` and `t` vertices, `f : E → ℕ` a flow,
`p : Fin k → List E` a family of arc lists and `w : Fin k → ℕ` a family of weights. Then `(p, w)`
is a flow decomposition of `f` if and only if every `p i` is a walk from `s` to `t`, every `w i` is
positive, and `f e = ∑ i, w i * (p i).count e` holds in `ℕ` for every arc `e`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 1 (displayed definition of a flow decomposition).
