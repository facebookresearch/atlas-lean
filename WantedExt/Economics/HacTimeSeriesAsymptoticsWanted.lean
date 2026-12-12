/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# HAC covariance estimation, unit-root asymptotics and GARCH stationarity

The Newey–West theorem, the Dickey–Fuller and Phillips unit-root limit theorem, and the
Engle–Bollerslev–Nelson–Bougerol–Picard stationarity and moment theorem for GARCH processes.
-/

@[expose] public section

namespace WantedExt.Economics.HacTimeSeriesAsymptoticsWanted

open MeasureTheory ProbabilityTheory Filter Matrix

/-- The sample autocovariance `Ω̂_j = (1/n) ∑_{t=j}^{n-1} g_t g_{t-j}ᵀ` of observations
`g_0, …, g_{n-1}`. Source: W. K. Newey and K. D. West, Econometrica 55(3) (1987),
https://doi.org/10.2307/1913610 -/
noncomputable def sampleAutocov {k : ℕ} (n j : ℕ) (g : ℕ → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => (1 / (n : ℝ)) * ∑ t ∈ Finset.range (n - j), g (t + j) a * g t b

/-- The Bartlett-kernel (Newey–West) estimator
`Ŝ_m = Ω̂_0 + ∑_{j=1}^m (1 - j/(m+1)) (Ω̂_j + Ω̂_jᵀ)`.
Source: https://doi.org/10.2307/1913610 -/
noncomputable def neweyWest {k : ℕ} (n m : ℕ) (g : ℕ → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  sampleAutocov n 0 g + ∑ j ∈ Finset.range m, (1 - ((j : ℝ) + 1) / ((m : ℝ) + 1)) •
    (sampleAutocov n (j + 1) g + (sampleAutocov n (j + 1) g)ᵀ)

/-- The past σ-algebra `σ(X_s : s ≤ t)`. Source: https://doi.org/10.2307/1913610 -/
@[instance_reducible]
def pastSigma {Ω E : Type*} [mE : MeasurableSpace E] (X : ℕ → Ω → E) (t : ℕ) :
    MeasurableSpace Ω :=
  ⨆ s, ⨆ (_ : s ≤ t), MeasurableSpace.comap (X s) mE

/-- The future σ-algebra `σ(X_s : s ≥ t)`. Source: https://doi.org/10.2307/1913610 -/
@[instance_reducible]
def futureSigma {Ω E : Type*} [mE : MeasurableSpace E] (X : ℕ → Ω → E) (t : ℕ) :
    MeasurableSpace Ω :=
  ⨆ s, ⨆ (_ : t ≤ s), MeasurableSpace.comap (X s) mE

/-- `α` bounds the strong-mixing coefficients:
`|P(A ∩ B) - P(A)P(B)| ≤ α_m` for `A ∈ σ(X_s : s ≤ t)`, `B ∈ σ(X_s : s ≥ t + m)`.
Source: https://doi.org/10.2307/1913610 -/
def IsAlphaMixingBound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (X : ℕ → Ω → E) (α : ℕ → ℝ) : Prop :=
  ∀ (t m : ℕ) (A B : Set Ω), @MeasurableSet Ω (pastSigma X t) A →
    @MeasurableSet Ω (futureSigma X (t + m)) B →
    |(P (A ∩ B)).toReal - (P A).toReal * (P B).toReal| ≤ α m

/-- `φ` bounds the uniform-mixing coefficients:
`|P(A ∩ B) - P(A)P(B)| ≤ φ_m P(A)` for `A ∈ σ(X_s : s ≤ t)`, `B ∈ σ(X_s : s ≥ t + m)`.
Source: https://doi.org/10.2307/1913610 -/
def IsPhiMixingBound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (X : ℕ → Ω → E) (φ : ℕ → ℝ) : Prop :=
  ∀ (t m : ℕ) (A B : Set Ω), @MeasurableSet Ω (pastSigma X t) A →
    @MeasurableSet Ω (futureSigma X (t + m)) B →
    |(P (A ∩ B)).toReal - (P A).toReal * (P B).toReal| ≤ φ m * (P A).toReal

/-- Mixing coefficients of size `-a`: `α_m ≤ C m^(-λ)` for some `λ > a`.
Source: https://doi.org/10.2307/1913610 -/
def HasMixingSize (α : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ lam : ℝ, a < lam ∧ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → α m ≤ C * (m : ℝ) ^ (-lam)

/-- `sup_t E‖h(z_t, θ₀)‖^q < ∞`. Source: https://doi.org/10.2307/1913610 -/
def MomentBound {Ω Z : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k p : ℕ} (z : ℕ → Ω → Z)
    (h : Z → (Fin p → ℝ) → Fin k → ℝ) (θ0 : Fin p → ℝ) (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ t, Integrable (fun ω => ‖h (z t ω) θ0‖ ^ q) P ∧
    ∫ ω, ‖h (z t ω) θ0‖ ^ q ∂P ≤ C

/-- Convergence in probability: `P(|X_n - c| ≥ ε) → 0` for every `ε > 0`.
Source: https://doi.org/10.2307/1913610 -/
def TendstoInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - c|}) atTop (nhds 0)

/-- Convergence in distribution of measurable `X_n`: `E f(X_n) → ∫ f dμ` for every bounded
continuous `f`. Source: P. C. B. Phillips, Econometrica 55(2) (1987),
https://doi.org/10.2307/1913237 -/
def ConvergesInDistribution {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) (μ : Measure E) : Prop :=
  (∀ n, Measurable (X n)) ∧ ∀ f : BoundedContinuousFunction E ℝ,
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (nhds (∫ x, f x ∂μ))

/-- `μ = N(0, V)` for positive semidefinite `V`: every linear form `x ↦ tᵀx` has law
`N(0, tᵀ V t)`. Source: https://doi.org/10.2307/1913237 -/
def IsCenteredGaussian {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) (V : Matrix ι ι ℝ) :
    Prop :=
  V.PosSemidef ∧ ∀ t : ι → ℝ, μ.map (fun x => ∑ j, t j * x j) =
    gaussianReal 0 (∑ i, ∑ j, t i * V i j * t j).toNNReal

/-- `μ = χ²_r`: the law of `‖Z‖²` for `Z ~ N(0, I_r)`. Source: https://doi.org/10.2307/1913610 -/
def IsChiSquared (μ : Measure ℝ) (r : ℕ) : Prop :=
  ∃ ν : Measure (Fin r → ℝ), IsCenteredGaussian ν (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    μ = ν.map (fun z => ∑ i, z i ^ 2)

/-- **Newey–West HAC theorem.** `Ŝ_m` is symmetric positive semidefinite for every sample and
every `m`. If `h_t = h(z_t, θ₀)` is covariance stationary with mean zero, autocovariances `Γ_j`
and long-run variance `S = Γ_0 + ∑_{j ≥ 1} (Γ_j + Γ_jᵀ)`; `z` is α-mixing of size
`-2r/(r-1)`, `r > 1`, or φ-mixing of size `-2r/(2r-1)`, `r ≥ 1`, with
`sup_t E‖h_t‖^{4r} < ∞`; `θ̂ - θ₀ = O_p(n^{-1/2})`; `h` is C¹ in `θ` on a neighborhood `N` of
`θ₀` with `sup_t E sup_N ‖∂h/∂θ‖² < ∞`; and `m(n) → ∞`, `m(n) = o(n^{1/4})`; then
`Ŝ_m →p S` for `ĥ_t = h(z_t, θ̂)`. Consequently sandwich variances `D Ŝ_m Dᵀ →p D S Dᵀ`
(consistent standard errors), and for nonsingular `S` and `√n ḡ →d N(0, S)` the Wald statistic
`n ḡᵀ Ŝ_m⁻¹ ḡ →d χ²_k`. Source: https://doi.org/10.2307/1913610 -/
theorem_wanted newey_west_hac_consistency_psd {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] (P : Measure Ω) [IsProbabilityMeasure P] {k p : ℕ} (z : ℕ → Ω → Z)
    (h : Z → (Fin p → ℝ) → Fin k → ℝ) (θ0 : Fin p → ℝ) (θh : ℕ → Ω → Fin p → ℝ)
    (Γ : ℕ → Matrix (Fin k) (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (m : ℕ → ℕ) :
    (∀ (n M : ℕ) (g : ℕ → Fin k → ℝ), (neweyWest n M g).PosSemidef) ∧
    ((∀ t, Measurable (z t)) → Measurable (Function.uncurry h) → (∀ n, Measurable (θh n)) →
      (∀ t a, ∫ ω, h (z t ω) θ0 a ∂P = 0) →
      (∀ j t a b, j ≤ t → ∫ ω, h (z t ω) θ0 a * h (z (t - j) ω) θ0 b ∂P = Γ j a b) →
      (∀ a b, HasSum (fun j => Γ (j + 1) a b + Γ (j + 1) b a) (S a b - Γ 0 a b)) →
      ((∃ r : ℝ, 1 < r ∧ (∃ α, IsAlphaMixingBound P z α ∧ HasMixingSize α (2 * r / (r - 1)))
          ∧ MomentBound P z h θ0 (4 * r)) ∨
        (∃ r : ℝ, 1 ≤ r ∧
          (∃ φ, IsPhiMixingBound P z φ ∧ HasMixingSize φ (2 * r / (2 * r - 1))) ∧
          MomentBound P z h θ0 (4 * r))) →
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
        P {ω | M < Real.sqrt (n : ℝ) * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal ε) →
      (∃ N : Set (Fin p → ℝ), IsOpen N ∧ θ0 ∈ N ∧
        (∀ x, ∀ θ ∈ N, DifferentiableAt ℝ (h x) θ) ∧
        (∀ x, ContinuousOn (fun θ => fderiv ℝ (h x) θ) N) ∧
        ∃ D : Z → ℝ, (∀ x, ∀ θ ∈ N, ‖fderiv ℝ (h x) θ‖ ≤ D x) ∧
          ∃ C : ℝ, ∀ t, Integrable (fun ω => D (z t ω) ^ 2) P ∧
            ∫ ω, D (z t ω) ^ 2 ∂P ≤ C) →
      Tendsto m atTop atTop →
      Tendsto (fun n => (m n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) →
      (∀ a b, TendstoInProbability P
        (fun n ω => neweyWest n (m n) (fun t => h (z t ω) (θh n ω)) a b) (S a b)) ∧
      (∀ (q : ℕ) (D : Matrix (Fin q) (Fin k) ℝ) (a b : Fin q), TendstoInProbability P
        (fun n ω => (D * neweyWest n (m n) (fun t => h (z t ω) (θh n ω)) * Dᵀ) a b)
        ((D * S * Dᵀ) a b)) ∧
      ∀ (gbar : ℕ → Ω → Fin k → ℝ) (Sinv : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ),
        S.det ≠ 0 → (∀ n a b, Measurable (fun ω => Sinv n ω a b)) →
        (∀ n ω, (neweyWest n (m n) (fun t => h (z t ω) (θh n ω))).det ≠ 0 →
          neweyWest n (m n) (fun t => h (z t ω) (θh n ω)) * Sinv n ω = 1) →
        (∃ ν, IsCenteredGaussian ν S ∧
          ConvergesInDistribution P (fun n ω => Real.sqrt n • gbar n ω) ν) →
        ∃ μ, IsChiSquared μ k ∧ ConvergesInDistribution P
          (fun n ω => (n : ℝ) * ∑ a, ∑ b, gbar n ω a * Sinv n ω a b * gbar n ω b) μ)

/-- `W` is a standard Brownian motion on `[0, 1]`: measurable coordinates, continuous paths on
`[0, 1]`, and centered Gaussian finite-dimensional laws with `Cov(W(r), W(s)) = min r s`.
Source: https://doi.org/10.2307/1913237 -/
def IsStandardBrownianMotion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ → Ω → ℝ) : Prop :=
  (∀ r, Measurable (W r)) ∧ (∀ ω, ContinuousOn (fun r => W r ω) (Set.Icc 0 1)) ∧
    ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) →
      IsCenteredGaussian (P.map (fun ω i => W (τ i) ω)) (Matrix.of fun i j => min (τ i) (τ j))

/-- The unit-root level `y_t = ∑_{s=1}^t u_s`, so `y_t = y_{t-1} + u_t`, `y_0 = 0`.
Source: D. A. Dickey and W. A. Fuller, JASA 74 (1979),
https://doi.org/10.1080/01621459.1979.10482531 -/
noncomputable def level (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, u (s + 1)

/-- `∑_{t=1}^n y_{t-1}²`. Source: https://doi.org/10.2307/1913237 -/
noncomputable def sumSqLag (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, level u t ^ 2

/-- `∑_{t=1}^n y_{t-1} u_t`. Source: https://doi.org/10.2307/1913237 -/
noncomputable def crossLag (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, level u t * u (t + 1)

/-- The least-squares estimator `ρ̂ = ∑ y_{t-1} y_t / ∑ y_{t-1}²`.
Source: https://doi.org/10.1080/01621459.1979.10482531 -/
noncomputable def rhoHat (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, level u t * level u (t + 1)) / sumSqLag u n

/-- The residual variance `s² = (1/n) ∑_{t=1}^n (y_t - ρ̂ y_{t-1})²`.
Source: https://doi.org/10.2307/1913237 -/
noncomputable def residVar (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (level u (t + 1) - rhoHat u n * level u t) ^ 2

/-- The `t`-statistic `t_ρ̂ = (ρ̂ - 1) (∑ y_{t-1}²)^{1/2} / s` for `ρ = 1`.
Source: https://doi.org/10.2307/1913237 -/
noncomputable def tStat (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (rhoHat u n - 1) * Real.sqrt (sumSqLag u n) / Real.sqrt (residVar u n)

/-- The Phillips corrected statistic
`Z_α = n(ρ̂ - 1) - (σ̂² - σ̂_u²)/(2 n⁻² ∑ y_{t-1}²)`. Source: https://doi.org/10.2307/1913237 -/
noncomputable def phillipsZAlpha (u : ℕ → ℝ) (n : ℕ) (s2 su2 : ℝ) : ℝ :=
  n * (rhoHat u n - 1) - (s2 - su2) / (2 * (sumSqLag u n / (n : ℝ) ^ 2))

/-- The partial-sum process `X_n(r) = n^{-1/2} y_{⌊nr⌋}`.
Source: https://doi.org/10.2307/1913237 -/
noncomputable def partialSumProcess (u : ℕ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  level u ⌊(n : ℝ) * r⌋₊ / Real.sqrt n

/-- `∫_0^1 x(r)² dr`. Source: https://doi.org/10.2307/1913237 -/
noncomputable def integralSqUnit (x : ℝ → ℝ) : ℝ :=
  integral (volume.restrict (Set.Icc (0 : ℝ) 1)) fun r => x r ^ 2

/-- The statistics `(n⁻² ∑ y_{t-1}², n⁻¹ ∑ y_{t-1} u_t, n(ρ̂ - 1), t_ρ̂)`.
Source: https://doi.org/10.2307/1913237 -/
noncomputable def unitRootStats (u : ℕ → ℝ) (n : ℕ) : Fin 4 → ℝ :=
  ![sumSqLag u n / (n : ℝ) ^ 2, crossLag u n / n, n * (rhoHat u n - 1), tStat u n]

/-- The Phillips limits `(σ² ∫W², (σ² W(1)² - σ_u²)/2, (W(1)² - σ_u²/σ²)/(2∫W²),
(σ² W(1)² - σ_u²)/(2 σ σ_u (∫W²)^{1/2}))` for a path `x` of `W`.
Source: https://doi.org/10.2307/1913237 -/
noncomputable def unitRootLimits (σsq σusq : ℝ) (x : ℝ → ℝ) : Fin 4 → ℝ :=
  ![σsq * integralSqUnit x, (σsq * x 1 ^ 2 - σusq) / 2,
    (x 1 ^ 2 - σusq / σsq) / (2 * integralSqUnit x),
    (σsq * x 1 ^ 2 - σusq) /
      (2 * Real.sqrt σsq * Real.sqrt σusq * Real.sqrt (integralSqUnit x))]

/-- The Dickey–Fuller limits `(∫W dW / ∫W², ∫W dW / (∫W²)^{1/2})` with
`∫_0^1 W dW = (W(1)² - 1)/2`. Source: https://doi.org/10.1080/01621459.1979.10482531 -/
noncomputable def dickeyFullerLimits (x : ℝ → ℝ) : Fin 2 → ℝ :=
  ![(x 1 ^ 2 - 1) / 2 / integralSqUnit x, (x 1 ^ 2 - 1) / 2 / Real.sqrt (integralSqUnit x)]

/-- **Dickey–Fuller / Phillips unit-root theorem.** Let `y_t = y_{t-1} + u_t`, `y_0 = 0`, with
`E u_t = 0`, `sup_t E|u_t|^β < ∞` for some `β > 2`, `σ² = lim n⁻¹ E S_n² > 0`,
`σ_u² = lim n⁻¹ ∑ E u_t² > 0` (as the `t`-limit requires), and strong mixing with
`∑ α_m^{1-2/β} < ∞`. Then the functional CLT `X_n ⇒ σW` holds (finite-dimensional laws jointly
with the statistics, plus asymptotic uniform equicontinuity, which characterizes weak
convergence to a continuous limit, as `D[0,1]` is not in Mathlib); the sample moments,
`n(ρ̂ - 1)` and `t_ρ̂` converge jointly to the Phillips limits; `s² →p σ_u²`; for i.i.d.
innovations `σ_u² = σ²` and the limits are the Dickey–Fuller ones; and for any consistent
`σ̂², σ̂_u²` the corrected `Z_α` converges, jointly with the statistics, to `∫W dW / ∫W²`.
Sources: https://doi.org/10.1080/01621459.1979.10482531; https://doi.org/10.2307/1913237 -/
theorem_wanted dickey_fuller_phillips_unit_root_limits {Ω Ω2 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω2] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω2)
    (W : ℝ → Ω2 → ℝ) (u : ℕ → Ω → ℝ) (β σsq σusq : ℝ) (α : ℕ → ℝ) :
    IsStandardBrownianMotion Q W →
    (∀ t, Measurable (u t)) → (∀ t, Integrable (u t) P ∧ ∫ ω, u t ω ∂P = 0) → 2 < β →
    (∃ C : ℝ, ∀ t, Integrable (fun ω => |u t ω| ^ β) P ∧ ∫ ω, |u t ω| ^ β ∂P ≤ C) →
    0 < σsq →
    Tendsto (fun n : ℕ => (∫ ω, level (fun s => u s ω) n ^ 2 ∂P) / n) atTop (nhds σsq) →
    0 < σusq →
    Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n, ∫ ω, u (t + 1) ω ^ 2 ∂P) / n) atTop
      (nhds σusq) →
    IsAlphaMixingBound P u α → Summable (fun m => α m ^ (1 - 2 / β)) →
    (∀ (m : ℕ) (τ : Fin m → ℝ), (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) →
      ConvergesInDistribution P
        (fun n ω => Sum.elim (fun i => partialSumProcess (fun s => u s ω) n (τ i))
          (unitRootStats (fun s => u s ω) n))
        (Q.map fun ω => Sum.elim (fun i => Real.sqrt σsq * W (τ i) ω)
          (unitRootLimits σsq σusq (fun r => W r ω)))) ∧
    (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {ω | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1, |r - s| < δ ∧
        ε < |partialSumProcess (fun i => u i ω) n r -
          partialSumProcess (fun i => u i ω) n s|} ≤ ENNReal.ofReal η) ∧
    TendstoInProbability P (fun n ω => residVar (fun s => u s ω) n) σusq ∧
    ((iIndepFun (fun t => u (t + 1)) P ∧ ∀ t, P.map (u (t + 1)) = P.map (u 1)) →
      σusq = σsq ∧ ConvergesInDistribution P
        (fun n ω => ![n * (rhoHat (fun s => u s ω) n - 1), tStat (fun s => u s ω) n])
        (Q.map fun ω => dickeyFullerLimits (fun r => W r ω))) ∧
    ∀ s2 su2 : ℕ → Ω → ℝ, (∀ n, Measurable (s2 n)) → (∀ n, Measurable (su2 n)) →
      TendstoInProbability P s2 σsq → TendstoInProbability P su2 σusq →
      ConvergesInDistribution P
        (fun n ω => Sum.elim (unitRootStats (fun s => u s ω) n)
          ![phillipsZAlpha (fun s => u s ω) n (s2 n ω) (su2 n ω)])
        (Q.map fun ω => Sum.elim (unitRootLimits σsq σusq (fun r => W r ω))
          ![dickeyFullerLimits (fun r => W r ω) 0])

/-- The past σ-algebra `σ(z_s : s ≤ t)` of an integer-indexed sequence.
Source: T. Bollerslev, J. Econometrics 31 (1986),
https://doi.org/10.1016/0304-4076(86)90063-1 -/
@[instance_reducible]
def pastSigmaZ {Ω : Type*} (z : ℤ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ s, ⨆ (_ : s ≤ t), MeasurableSpace.comap (z s) inferInstance

/-- `z` is i.i.d. with `E z = 0`, `E z² = 1`.
Source: https://doi.org/10.1016/0304-4076(86)90063-1 -/
def IsIidInnovation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (z : ℤ → Ω → ℝ) :
    Prop :=
  (∀ t, Measurable (z t)) ∧ iIndepFun z P ∧ (∀ t, P.map (z t) = P.map (z 0)) ∧
    Integrable (z 0) P ∧ Integrable (fun ω => z 0 ω ^ 2) P ∧ ∫ ω, z 0 ω ∂P = 0 ∧
    ∫ ω, z 0 ω ^ 2 ∂P = 1

/-- `(ε, σ²)` solves the GARCH(p,q) equations almost surely: `ε_t = σ_t z_t` and
`σ_t² = ω + ∑_{i=1}^q α_i ε_{t-i}² + ∑_{j=1}^p β_j σ_{t-j}²`, `σ_t² ≥ 0`.
Source: https://doi.org/10.1016/0304-4076(86)90063-1 -/
def IsGarchSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p q : ℕ} (w : ℝ)
    (a : Fin q → ℝ) (b : Fin p → ℝ) (z ε s2 : ℤ → Ω → ℝ) : Prop :=
  ∀ᶠ ω in ae P, ∀ t : ℤ, 0 ≤ s2 t ω ∧ ε t ω = Real.sqrt (s2 t ω) * z t ω ∧
    s2 t ω = w + ∑ i : Fin q, a i * ε (t - ((i.val + 1 : ℕ) : ℤ)) ω ^ 2 +
      ∑ j : Fin p, b j * s2 (t - ((j.val + 1 : ℕ) : ℤ)) ω

/-- The solution is nonanticipative: `ε_t` is `σ(z_s : s ≤ t)`-measurable and `σ_t²` is
`σ(z_s : s ≤ t - 1)`-measurable. Source: https://doi.org/10.1016/0304-4076(86)90063-1 -/
def IsNonanticipative {Ω : Type*} (z ε s2 : ℤ → Ω → ℝ) : Prop :=
  ∀ t, @Measurable Ω ℝ (pastSigmaZ z t) _ (ε t) ∧
    @Measurable Ω ℝ (pastSigmaZ z (t - 1)) _ (s2 t)

/-- Covariance stationarity: finite second moments, constant mean, and `E ε_t ε_{t+h}`
independent of `t`. Source: https://doi.org/10.1016/0304-4076(86)90063-1 -/
def IsCovStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℤ → Ω → ℝ) :
    Prop :=
  (∀ t, Integrable (ε t) P ∧ Integrable (fun ω => ε t ω ^ 2) P) ∧
    (∀ t s, ∫ ω, ε t ω ∂P = ∫ ω, ε s ω ∂P) ∧
    ∀ t s h : ℤ, ∫ ω, ε t ω * ε (t + h) ω ∂P = ∫ ω, ε s ω * ε (s + h) ω ∂P

/-- Strict stationarity: the path law is invariant under the shift `t ↦ t + 1`.
Source: D. B. Nelson, Econometric Theory 6 (1990),
https://doi.org/10.1017/s0266466600005296 -/
def IsStrictlyStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℤ → Ω → ℝ) :
    Prop :=
  ∀ S : Set (ℤ → ℝ), MeasurableSet S →
    P {ω | (fun t => ε (t + 1) ω) ∈ S} = P {ω | (fun t => ε t ω) ∈ S}

/-- Ergodicity: every shift-invariant measurable set of paths has probability `0` or `1`.
Source: P. Bougerol and N. Picard, J. Econometrics 52 (1992),
https://doi.org/10.1016/0304-4076(92)90067-2 -/
def IsErgodicProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℤ → Ω → ℝ) :
    Prop :=
  ∀ S : Set (ℤ → ℝ), MeasurableSet S → (∀ x : ℤ → ℝ, (fun t => x (t + 1)) ∈ S ↔ x ∈ S) →
    P {ω | (fun t => ε t ω) ∈ S} = 0 ∨ P {ω | (fun t => ε t ω) ∈ S} = 1

/-- Martingale difference: `ε_t` is integrable and `∫_A ε_t = 0` for `A ∈ σ(z_s : s ≤ t - 1)`.
Source: https://doi.org/10.1016/0304-4076(86)90063-1 -/
def IsMartingaleDifference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z ε : ℤ → Ω → ℝ) : Prop :=
  ∀ t, Integrable (ε t) P ∧
    ∀ A : Set Ω, @MeasurableSet Ω (pastSigmaZ z (t - 1)) A → integral (P.restrict A) (ε t) = 0

/-- `μ(α, β, m) = ∑_{j=0}^m C(m,j) a_j α^j β^{m-j}` with `a_j = ∏_{i=1}^j (2i - 1)`.
Source: https://doi.org/10.1016/0304-4076(86)90063-1 -/
noncomputable def garchMomentIndex (a1 b1 : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
    (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) * a1 ^ j * b1 ^ (m - j)

/-- The kurtosis `E X⁴ / (E X²)²`. Source: R. F. Engle, Econometrica 50(4) (1982),
https://doi.org/10.2307/1912773 -/
noncomputable def kurtosis {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω ^ 4 ∂P) / (∫ ω, X ω ^ 2 ∂P) ^ 2

/-- **Engle–Bollerslev GARCH stationarity and moments.** For i.i.d. `z` with `E z = 0`,
`E z² = 1`, `ω > 0`, `α_i, β_j ≥ 0`: a nonanticipative covariance-stationary GARCH(p,q)
solution exists iff `A(1) + B(1) < 1`; then `(ε, σ²)` is a.s. unique, `ε` is strictly
stationary and ergodic (Nelson; Bougerol–Picard), a martingale difference with `E ε_t = 0`,
`Var ε_t = ω/(1 - A(1) - B(1))` and zero autocovariances. For Gaussian `z`, a strictly
stationary nonanticipative GARCH(1,1) solution has `E ε^{2m} < ∞` iff `μ(α₁, β₁, m) < 1`, and
ARCH(1) has `E ε^{2m} < ∞` iff `α₁^m ∏_{j=1}^m (2j - 1) < 1`; when `3α₁² < 1` its kurtosis is
`3(1 - α₁²)/(1 - 3α₁²) ≥ 3`, with equality iff `α₁ = 0`.
Sources: https://doi.org/10.2307/1912773; https://doi.org/10.1016/0304-4076(86)90063-1;
https://doi.org/10.1017/s0266466600005296; https://doi.org/10.1016/0304-4076(92)90067-2 -/
theorem_wanted engle_bollerslev_garch_stationarity_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : ℤ → Ω → ℝ) :
    IsIidInnovation P z →
    (∀ (p q : ℕ) (w : ℝ) (a : Fin q → ℝ) (b : Fin p → ℝ), 0 < w → (∀ i, 0 ≤ a i) →
      (∀ j, 0 ≤ b j) →
      ((∃ ε s2 : ℤ → Ω → ℝ, IsGarchSolution P w a b z ε s2 ∧ IsNonanticipative z ε s2 ∧
          IsCovStationary P ε) ↔ ∑ i, a i + ∑ j, b j < 1) ∧
      (∑ i, a i + ∑ j, b j < 1 → ∀ ε s2 : ℤ → Ω → ℝ, IsGarchSolution P w a b z ε s2 →
        IsNonanticipative z ε s2 → IsCovStationary P ε →
        IsStrictlyStationary P ε ∧ IsErgodicProcess P ε ∧ IsMartingaleDifference P z ε ∧
        (∀ t, ∫ ω, ε t ω ∂P = 0 ∧
          ∫ ω, ε t ω ^ 2 ∂P = w / (1 - (∑ i, a i + ∑ j, b j))) ∧
        (∀ t s, t ≠ s → ∫ ω, ε t ω * ε s ω ∂P = 0) ∧
        ∀ e2 v2 : ℤ → Ω → ℝ, IsGarchSolution P w a b z e2 v2 →
          IsNonanticipative z e2 v2 → IsCovStationary P e2 →
          ∀ᶠ ω in ae P, ∀ t, e2 t ω = ε t ω ∧ v2 t ω = s2 t ω)) ∧
    ((∀ t, P.map (z t) = gaussianReal 0 1) →
      (∀ w a1 b1 : ℝ, 0 < w → 0 ≤ a1 → 0 ≤ b1 → ∀ ε s2 : ℤ → Ω → ℝ,
        IsGarchSolution P w ![a1] ![b1] z ε s2 → IsNonanticipative z ε s2 →
        IsStrictlyStationary P ε → ∀ m : ℕ, 1 ≤ m →
          ((∀ t, Integrable (fun ω => ε t ω ^ (2 * m)) P) ↔ garchMomentIndex a1 b1 m < 1)) ∧
      ∀ w a1 : ℝ, 0 < w → 0 ≤ a1 → ∀ ε s2 : ℤ → Ω → ℝ,
        IsGarchSolution P w ![a1] (![] : Fin 0 → ℝ) z ε s2 → IsNonanticipative z ε s2 →
        IsStrictlyStationary P ε →
        (∀ m : ℕ, 1 ≤ m → ((∀ t, Integrable (fun ω => ε t ω ^ (2 * m)) P) ↔
          a1 ^ m * ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1) < 1)) ∧
        (3 * a1 ^ 2 < 1 → ∀ t, kurtosis P (ε t) = 3 * (1 - a1 ^ 2) / (1 - 3 * a1 ^ 2) ∧
          3 ≤ kurtosis P (ε t) ∧ (kurtosis P (ε t) = 3 ↔ a1 = 0)))

end WantedExt.Economics.HacTimeSeriesAsymptoticsWanted
