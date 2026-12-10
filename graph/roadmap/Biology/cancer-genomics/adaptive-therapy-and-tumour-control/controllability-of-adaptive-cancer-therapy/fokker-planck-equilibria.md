# Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty

Let
`μ > 0`, `σ ≠ 0` and `x_L > 0`, write `γ = σ² / μ`, and let
`Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)` for `δ ≠ 0` and `Φ_0(y) = -(μ / 2) log y` (`transition`).

1. **Quasi-invariant limit.** Let `φ` be differentiable with differentiable `φ'`, `|φ'| ≤ M₁`,
   `|φ''| ≤ M₂` and `K`-Lipschitz `φ''`. Let `ν_ε` be a probability law of the noise `η` for
   every real `ε`, and for every transition size `ε > 0` let `ν_ε` have `∫ |η|³ dν_ε < ∞`,
   mean `0` and variance `ε σ²`; assume `(∫ |η|³ dν_ε) / ε → 0` as `ε → 0⁺`. For every
   `ε > 0` let the transition function `Φε(ε, ·)` be measurable with
   `|Φε(ε, x / x_L)| ≤ ε g(x)` for `x > 0`, let `Φε(ε, x / x_L) / ε → Φ_δ(x / x_L)` as
   `ε → 0⁺` for every `x > 0`, and let `f` be measurable, `f ≥ 0` on `(0, ∞)`, with
   `(x g(x) + x² g(x)² + x³ g(x)³ + x² + x³) f(x)` integrable on `(0, ∞)`. Then
   `(1 / ε) ∫_{(0, ∞)} ⟨φ(x') - φ(x)⟩ f(x) dx → ∫_{(0, ∞)} (L φ)(x) f(x) dx` as `ε → 0⁺`, where
   `x' = x + Φε(ε, x / x_L) x + x η` (`collisionIncrement`) and
   `(L φ)(x) = Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)` (`fokkerPlanckGenerator`): the weak
   kinetic equation converges to the weak form of
   `∂_τ f = ∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]`.
2. **Gompertz equilibrium (`δ = 0`).** The lognormal density
   `f^∞(x) = exp(-(log x - k)² / (2 γ)) / (√(2 π γ) x)`, `k = log x_L - γ`
   (`lognormalEquilibrium`), is a stationary probability density of the Fokker–Planck equation
   with no flux at `0` (`IsNoFluxEquilibrium`), every such density equals it on `(0, ∞)`, and
   every power moment `∫_{(0, ∞)} x ^ n f^∞(x) dx` is finite (thin tails).
3. **von Bertalanffy equilibria (`δ < 0`).** The Amoroso density
   `f^∞(x) = (|δ| / Γ(k / |δ|)) θ ^ k / x ^ (k + 1) exp(-(θ / x) ^ |δ|)`, with
   `k = 1 / (γ |δ|) + 1` and `θ = x_L (1 / (γ δ²)) ^ (1 / |δ|)` (`amorosoEquilibrium`,
   `amorosoShape`, `amorosoScale`), is a no-flux equilibrium, every no-flux equilibrium equals
   it on `(0, ∞)`, `x ↦ x ^ n f^∞(x)` is integrable on `(0, ∞)` exactly when `n < k`, and
   `x ^ (k + 1) f^∞(x) → (|δ| / Γ(k / |δ|)) θ ^ k` as `x → ∞` (fat, polynomially decaying
   tails).
4. **Gompertz limit.** For every `x > 0` the Amoroso equilibrium at `x` tends to the lognormal
   equilibrium at `x` as `δ → 0⁻`.
5. **Stochastic Galerkin stability.** Let `f̂_k(τ, x)`, `k = 0, …, M`, solve
   `∂_τ f̂_k = ∂_x [∑_h A_kh(x) f̂_h + D(x) ∂_x f̂_k]` for `τ, x > 0`. Assume the symmetry
   `A_kh(x) = A_hk(x)` for all `x`; that each `A_kh` is differentiable at every `x > 0` with
   `|∂_x A_kh(x)| ≤ C_A`; and `D ≥ 0` on `(0, ∞)`. Assume, for every `τ > 0`: `f̂_k(τ, ·)` and
   the flux `∑_h A_kh f̂_h + D ∂_x f̂_k` are differentiable at every `x > 0`; the energy
   `‖f̂(τ)‖²` (`galerkinEnergy`) has derivative `∑_k ∫_{(0, ∞)} 2 f̂_k ∂_τ f̂_k dx` at `τ`;
   `f̂_k²`, `f̂_k ∂_τ f̂_k`, `∂_x f̂_k A_kh f̂_h` and `D (∂_x f̂_k)²` are integrable on `(0, ∞)`;
   and `f̂_k` times the flux and `A_kh f̂_k f̂_h` tend to `0` as `x → 0⁺` and as `x → ∞`.
   Assume also that `‖f̂(τ)‖²` is continuous at `τ = 0` from the right. Then
   `‖f̂(τ)‖² ≤ e^((M + 1) C_A τ) ‖f̂(0)‖²` for every `τ ≥ 0`.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (8) to (13) and the lognormal and Amoroso densities after equation (13), and Section 5.1, equations (29) and (30) and Theorem 5.1.
