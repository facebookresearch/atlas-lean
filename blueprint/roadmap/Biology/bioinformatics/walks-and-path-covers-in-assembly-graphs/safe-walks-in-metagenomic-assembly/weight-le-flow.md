# Weights are bounded by the flow on their paths

Let `tail head : E → V` be an arc network
with decidable equality on arcs, and `(p, w)` a flow decomposition of the flow `f : E → ℕ` into `k`
walks from `s` to `t`. If the arc `e` is an entry of `p j`, then `w j ≤ f e`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 1 (the defining identity `f(a) = ∑ᵢ wᵢ 𝟏_{pᵢ}(a)`).
