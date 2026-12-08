# Weak solution of a reaction–diffusion equation with Neumann condition

For a diffusivity
`D`, a reaction term `F(x, t, w)` (`F t x w`), initial data `u₀` and `T > 0`, a function `u`
(`u t x`) with weak spatial gradient `Du` is a weak solution of
`u_t − ∇·(D ∇u) = F(x, t, u)` in `Ω_T`, `∇u · n = 0` on `∂Ω × (0, T)`, `u(·, 0) = u₀`, when

1. `u ∈ V²(Ω_T) = L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))`, with weak spatial gradient `Du`;
2. `∂_t u ∈ L²(0, T; (H¹(Ω))*)`: some `C` bounds `|∫∫_{Ω_T} u ∂_t φ|` by
   `C (∫∫_{Ω_T} (φ² + |∇φ|²))^{1/2}` for every test function `φ` on `(0, T)`;
3. `t ↦ u(·, t)` is continuous from `[0, T]` into `L²(Ω)` (the embedding (2.3)), and
   `u(·, 0) = u₀` almost everywhere on `Ω`: the initial condition holds in `L²(Ω)`;
4. `(x, t) ↦ F(x, t, u(x, t))` is integrable on `Ω_T`;
5. for every test function `φ` on `(0, T)` (`IsSpaceTimeTestFunction`),
   `∫∫_{Ω_T} (−u ∂_t φ + D ∇u · ∇φ) = ∫∫_{Ω_T} F(x, t, u) φ`: the source's identity (3.1)
   `∫_0^T ⟨∂_t u, ϕ⟩ + ∫∫ D ∇u ∇ϕ = ∫∫ F ϕ` for these `φ`, with the duality term
   `∫_0^T ⟨∂_t u, φ⟩` written as `−∫∫_{Ω_T} u ∂_t φ`.

Integrals are Lebesgue integrals, taken to be `0` when the integrand is not integrable.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), Definition 3.1 and the embedding (2.3).
