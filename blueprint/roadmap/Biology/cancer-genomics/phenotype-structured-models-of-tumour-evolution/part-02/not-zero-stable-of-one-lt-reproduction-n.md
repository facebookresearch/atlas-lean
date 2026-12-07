# Instability above the threshold

**Instability above the threshold** (Doumic-Jauffret, Kim and Perthame, Proposition 5.5).
In the leukaemic stem cell model
(`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` continuous,
positive, strictly decreasing in `A` and tending to `0`, and activation rate `ω(y)` continuous,
positive, strictly decreasing in `y` and tending to `0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), if
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx > 1`, then the zero steady state is
unstable: it is not Lyapunov stable among nonnegative solutions for the total population
`A(t) + ∫₀¹ Ω(x, t) dx`. The source's proof of Proposition 5.5 uses a bound on `∂α/∂A`, which
`Model` does not assume: it does not require `α` to be differentiable in `A`.

## Sources

- Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.5.
