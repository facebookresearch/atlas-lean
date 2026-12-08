# Strong solution of the state system

For `ε, τ > 0`, initial data `(φ₀, μ₀, σ₀)` and a
control `u = (P, χ, η, C)`, a triple `(φ, μ, σ)` with time derivatives `φt, μt, σt`, gradients
`Dφ, Dμ, Dσ`, Hessian `D2φ`, gradient `Dφt` and Hessian `D2φt` of `φt`, Neumann Laplacians
`Lμ, Lσ` and a separation level `rStar < ℓ`, such that:

* `φt, μt, σt` are the time derivatives of forward primitives `φ, μ, σ` with initial values
  `φ₀, μ₀, σ₀` (`IsForwardPrimitive`);
* `Dφ`, `Dφt` and `D2φ i`, `D2φt i` are `L²(Q)` gradients of `φ`, `φt` and `Dφ i`, `Dφt i`
  (`HasL2Gradient`), `ess sup_t (‖φ(t)‖ + ∑ᵢ ‖∂ᵢφ(t)‖ + ‖φt(t)‖ + ∑ᵢ ‖∂ᵢφt(t)‖)` is finite (norms of
  `L²(Ω)`) and `φt ∈ L^∞(Q)`;
* `η (∫_Q Δφ ψ + ∫_Q ∇φ · ∇ψ) = 0` for every `C^∞` function `ψ` with compact support in
  `(0, T) × ℝᵈ`, where `Δφ = ∑ᵢ D2φ i i`;
* `|φ| ≤ rStar` a.e. in `Q`;
* `Lμ, Lσ` are Neumann Laplacians of `μ, σ` with gradients `Dμ, Dσ` (`IsNeumannLaplacian`),
  `ess sup_t (‖μ(t)‖ + ∑ᵢ ‖∂ᵢμ(t)‖)` and `ess sup_t (‖σ(t)‖ + ∑ᵢ ‖∂ᵢσ(t)‖)` are finite, and
  `μ, σ ∈ L^∞(Q)`;
* a.e. in `Q`: `ε μt + φt - Lμ = (P σ - A) f(φ)`,
  `μ = τ φt + a φ - J * φ + F'(φ) - χ σ` and `σt - Lσ + B (σ - σS) + C σ f(φ) = -η Δφ`.

## Sources

- Rocca–Scarpa–Signori, arXiv:2009.11159, (1.6)–(1.10) and the class (2.14)–(2.16) of Theorem 2.2.
