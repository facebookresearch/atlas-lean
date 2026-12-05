# Variational solution of the state system on `(0, τ)`

For controls `u, v` and initial
data `φ₀, σ₀`, the fields `φ, μ, σ` with spatial gradient fields `Dφ, Dμ, Dσ` satisfy:
* for a.e. `t ∈ (0, τ)`, `Dφ t`, `Dμ t`, `Dσ t` are weak gradients on `Ω` of `φ t`, `μ t`, `σ t`;
* `μ = A F'(φ) + B a φ - B J ∗ φ - χ σ` a.e. on `Q_τ` (`chemicalPotential`);
* for every time test function `θ` on `(0, τ)` and every test function `ζ` on `ℝᴺ`, with
  `R = P(φ)(σ + χ(1 - φ) - μ)` (`flux`), the integrands are integrable on `Q_τ` and
  `∫_{Q_τ} (-φ ζ θ' + (⟪∇μ, ∇ζ⟫ - (R - h(φ) u) ζ) θ) = 0`,
  `∫_{Q_τ} (-σ ζ θ' + (⟪∇σ - χ ∇φ, ∇ζ⟫ - (-R + v) ζ) θ) = 0`;
* `‖φ(t) - φ₀‖_{L²(Ω)} → 0` and `‖σ(t) - σ₀‖_{L²(Ω)} → 0` as `t → 0⁺`.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorem 2.1, formulation (2.3)–(2.5).
