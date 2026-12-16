# Spatially homogeneous weak solutions

Let `Ω` be measurable with finite measure, `T > 0`,
and `f : ℝ → ℝ` differentiable with continuous derivative `f'`. If `F(x, t, f(t)) = f'(t)` for
all `t ∈ (0, T)` and `x ∈ Ω`, and `u₀ = f(0)` on `Ω`, then `u(x, t) = f(t)` is a weak solution, in
the sense of `IsNeumannWeakSolution` (with weak gradient `0`), of
`u_t − ∇·(D ∇u) = F(x, t, u)`, `∇u · n = 0`, `u(·, 0) = u₀`, for every diffusivity `D`: a solution
of the ordinary differential equation `f' = F(·, ·, f)` solves the Neumann problem. This covers
the constant solutions `0` and `1` of the Fisher–KPP model and its logistic solutions for a
constant growth rate.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), Definition 3.1.
