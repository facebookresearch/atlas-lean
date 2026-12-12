# Bounded domain with smooth boundary

A set `Ω ⊆ ℝ^d` is a bounded domain with smooth
boundary when it is bounded, connected (in particular nonempty), and has smooth boundary in the
sense of `Manifold.HasSmoothBoundary` for `ℝ^d` modelled on itself: `Ω` is open, and near each
point `p ∈ ∂Ω` it is the strict sublevel set `{ρ < 0}` of a `C^∞` function `ρ` with `ρ p = 0` and
`Dρ(p) ≠ 0`.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), Section 1, "a bounded domain with a smooth boundary `∂Ω`".
