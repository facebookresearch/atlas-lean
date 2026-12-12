/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuous-time portfolio choice, forward rates and insider trading

Merton's portfolio rules, the Heath–Jarrow–Morton drift condition and Kyle's linear equilibrium.
-/

@[expose] public section

namespace WantedExt.Economics.ContinuousTimePortfolioMicrostructureWanted

open MeasureTheory

/-- `∫_[a,b] g(s) ds` for Lebesgue measure. -/
noncomputable def timeInt (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ s, g s ∂((volume : Measure ℝ).restrict (Set.Icc a b))

/-- `W` is a `d`-dimensional standard `F`-Brownian motion on `[0, τ]` under `P`: `W 0 = 0`,
continuous adapted paths, increments `v · (W t - W s) ~ N(0, (t - s)|v|²)` independent of `F s`
for `0 ≤ s ≤ t ≤ τ`.
Source: Merton (1971), https://doi.org/10.1016/0022-0531(71)90038-x. -/
def IsBrownianMotionOn {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ mΩ) (W : ℝ → Ω → Fin d → ℝ) (tau : ℝ) : Prop :=
  (∀ ω, W 0 ω = 0) ∧ (∀ ω, Continuous fun t => W t ω) ∧
  (∀ t, @Measurable Ω (Fin d → ℝ) (F t) _ (W t)) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ tau → ∀ v : Fin d → ℝ,
    P.map (fun ω => ∑ i, v i * (W t ω i - W s ω i)) =
      ProbabilityTheory.gaussianReal 0 ((t - s) * ∑ i, v i ^ 2).toNNReal) ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ tau → ∀ A, @MeasurableSet Ω (F s) A →
    ∀ B : Set (Fin d → ℝ), MeasurableSet B → P (A ∩ (fun ω => W t ω - W s ω) ⁻¹' B) =
      P A * P ((fun ω => W t ω - W s ω) ⁻¹' B)

/-- `W` is a standard `F`-Brownian motion on `[0, ∞)`. -/
def IsBrownianMotion {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (F : Filtration ℝ mΩ) (W : ℝ → Ω → Fin d → ℝ) : Prop :=
  ∀ tau : ℝ, IsBrownianMotionOn P F W tau

/-- Progressive measurability with respect to filtration `F`: for every `t ≥ 0`,
`(s, ω) ↦ X s ω` is `ℬ([0, t]) ⊗ F t`-measurable on `[0, t] × Ω`. -/
def ProgMeasurable {Ω β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    (F : Filtration ℝ mΩ) (X : ℝ → Ω → β) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    @Measurable (Set.Icc (0 : ℝ) t × Ω) β (@Prod.instMeasurableSpace _ _ _ (F t)) _
      (fun p => X p.1.1 p.2)

/-- A filtered probability space with Brownian motion `W` and its Itô integral
`stochInt H t = ∫_0^t H dW` on progressive integrands with `∫_0^t |H|² < ∞` a.s., fixed by its
value on simple predictable integrands, the Itô isometry, and continuity in probability
(`∫⁻_0^t |H n - H|² → 0` in probability gives `∫_0^t H n dW → ∫_0^t H dW` in probability).
Source: https://doi.org/10.2307/2951677. -/
structure ItoSetup (Ω : Type*) [mΩ : MeasurableSpace Ω] (d : ℕ) where
  P : Measure Ω
  isProb : IsProbabilityMeasure P
  F : Filtration ℝ mΩ
  W : ℝ → Ω → Fin d → ℝ
  isBM : IsBrownianMotion P F W
  stochInt : (ℝ → Ω → Fin d → ℝ) → ℝ → Ω → ℝ
  simple : ∀ (n : ℕ) (τ : ℕ → ℝ) (ξ : ℕ → Ω → Fin d → ℝ), 0 ≤ τ 0 → Monotone τ →
    (∀ k, @Measurable Ω (Fin d → ℝ) (F (τ k)) _ (ξ k)) → (∀ k, ∃ C, ∀ ω i, |ξ k ω i| ≤ C) →
    ∀ t ω, stochInt (fun s ω' i => ∑ k ∈ Finset.range n,
        (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ => ξ k ω' i) s) t ω =
      ∑ k ∈ Finset.range n, ∑ i, ξ k ω i * (W (min (τ (k + 1)) t) ω i - W (min (τ k) t) ω i)
  isometry : ∀ H K : ℝ → Ω → Fin d → ℝ, ProgMeasurable F H → ProgMeasurable F K →
    ∀ t, 0 ≤ t →
    (∀ᵐ ω ∂P, Integrable (fun s => ∑ i, H s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ᵐ ω ∂P, Integrable (fun s => ∑ i, K s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    Integrable (fun ω => timeInt 0 t fun s => ∑ i, H s ω i ^ 2) P →
    Integrable (fun ω => timeInt 0 t fun s => ∑ i, K s ω i ^ 2) P →
    ∫ ω, (stochInt H t ω - stochInt K t ω) ^ 2 ∂P =
      ∫ ω, timeInt 0 t (fun s => ∑ i, (H s ω i - K s ω i) ^ 2) ∂P
  probCont : ∀ (Hs : ℕ → ℝ → Ω → Fin d → ℝ) (H : ℝ → Ω → Fin d → ℝ),
    (∀ n, ProgMeasurable F (Hs n)) → ProgMeasurable F H → ∀ t, 0 ≤ t →
    (∀ n, ∀ᵐ ω ∂P, Integrable (fun s => ∑ i, Hs n s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ᵐ ω ∂P, Integrable (fun s => ∑ i, H s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤
      ∫⁻ s, ENNReal.ofReal (∑ i, (Hs n s ω i - H s ω i) ^ 2)
        ∂((volume : Measure ℝ).restrict (Set.Icc 0 t))}) Filter.atTop (nhds 0)) →
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n => P {ω | ε ≤
      |stochInt (Hs n) t ω - stochInt H t ω|}) Filter.atTop (nhds 0)

  stochInt_cont : ∀ H : ℝ → Ω → Fin d → ℝ, ProgMeasurable F H →
    (∀ t, 0 ≤ t → ∀ᵐ ω ∂P, Integrable (fun s => ∑ i, H s ω i ^ 2)
      ((volume : Measure ℝ).restrict (Set.Icc 0 t))) →
    (∀ t, 0 ≤ t → @Measurable Ω ℝ (F t) _ (stochInt H t)) ∧
      ∀ᵐ ω ∂P, ContinuousOn (fun t => stochInt H t ω) (Set.Ici 0)

/-- Merton market: rate `r`, drifts `μ`, invertible volatility `σ`, `Σ = σ σᵀ`.
Source: https://doi.org/10.1016/0022-0531(71)90038-x. -/
structure MertonMarket (d : ℕ) where
  r : ℝ
  mu : Fin d → ℝ
  sigma : Matrix (Fin d) (Fin d) ℝ
  sigma_inv : IsUnit sigma.det

/-- `v = Σ⁻¹ (μ - r 1)`, stated as `Σ v = μ - r 1` with `Σ i j = ∑ k, σ i k σ j k`. -/
def IsMertonDirection {d : ℕ} (M : MertonMarket d) (v : Fin d → ℝ) : Prop :=
  ∀ i, ∑ j, (∑ k, M.sigma i k * M.sigma j k) * v j = M.mu i - M.r

/-- `ν = (δ - (1 - γ)(r + θ²/(2γ)))/γ` with `θ² = (μ - r1) · v`, `v = Σ⁻¹(μ - r1)`. -/
noncomputable def mertonRate {d : ℕ} (M : MertonMarket d) (v : Fin d → ℝ) (γ δ : ℝ) : ℝ :=
  (δ - (1 - γ) * (M.r + (∑ i, (M.mu i - M.r) * v i) / (2 * γ))) / γ

/-- Value `ν^(-γ) x^(1-γ)/(1-γ)` for `γ ≠ 1` and `log(δx)/δ + (r + θ²/2 - δ)/δ²` for `γ = 1`.
Source: https://doi.org/10.1016/0022-0531(71)90038-x. -/
noncomputable def mertonValue {d : ℕ} (M : MertonMarket d) (v : Fin d → ℝ) (γ δ x : ℝ) : ℝ :=
  if γ = 1 then Real.log (δ * x) / δ + (M.r + (∑ i, (M.mu i - M.r) * v i) / 2 - δ) / δ ^ 2
  else mertonRate M v γ δ ^ (-γ) * x ^ (1 - γ) / (1 - γ)

/-- CRRA utility on `c > 0`: `c^(1-γ)/(1-γ)` for `γ ≠ 1`, `log c` for `γ = 1`. -/
noncomputable def crra (γ c : ℝ) : ℝ :=
  if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)

/-- Admissible policy on `[0, T]` from wealth `x`: progressive `c`, `π`, `X`, continuous wealth,
`c > 0` and `X > 0` on `[0, T)`, `X T ≥ 0`, `∫_0^T (c + |π|²) < ∞` a.s., and a.s.
simultaneously for `t ∈ [0, T]`,
`X t = x + ∫_0^t (r X + π·(μ - r1) - c) ds + ∫_0^t πᵀσ dW`. -/
def IsAdmissibleOn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d)
    (M : MertonMarket d) (x T : ℝ) (c : ℝ → Ω → ℝ) (π : ℝ → Ω → Fin d → ℝ)
    (X : ℝ → Ω → ℝ) : Prop :=
  ProgMeasurable B.F c ∧ ProgMeasurable B.F π ∧ ProgMeasurable B.F X ∧
  (∀ ω, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)) ∧
  (∀ t, 0 ≤ t → t < T → ∀ ω, 0 < c t ω ∧ 0 < X t ω) ∧ (∀ ω, 0 ≤ X T ω) ∧
  (∀ᵐ ω ∂B.P, Integrable (fun s => c s ω + ∑ i, π s ω i ^ 2)
    ((volume : Measure ℝ).restrict (Set.Icc 0 T))) ∧
  ∀ᵐ ω ∂B.P, ∀ t ∈ Set.Icc 0 T, X t ω = x +
    timeInt 0 t (fun s => M.r * X s ω + ∑ i, π s ω i * (M.mu i - M.r) - c s ω) +
    B.stochInt (fun s ω' j => ∑ i, π s ω' i * M.sigma i j) t ω

/-- Path utility `∫_0^∞ e^(-δt) U(c t) dt`. -/
noncomputable def pathUtilityInf (γ δ : ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ t, Real.exp (-δ * t) * crra γ (c t) ∂((volume : Measure ℝ).restrict (Set.Ici 0))

/-- Finite expected infinite-horizon utility: the path integrand is integrable a.s. and
`ω ↦ ∫_0^∞ e^(-δt) U(c t ω) dt` is integrable. -/
def HasFiniteUtilityInf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d)
    (γ δ : ℝ) (c : ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂B.P, Integrable (fun t => Real.exp (-δ * t) * crra γ (c t ω))
    ((volume : Measure ℝ).restrict (Set.Ici 0))) ∧
  Integrable (fun ω => pathUtilityInf γ δ (fun t => c t ω)) B.P

/-- **Merton's infinite-horizon rules.** If `ν > 0`, the policy `π = v X / γ`, `c = ν X`, with
`v = Σ⁻¹(μ - r1)`, has finite expected utility `V(x)` and every admissible policy with finite
expected utility attains at most `V(x)`.
Sources: https://doi.org/10.2307/1926560, https://doi.org/10.1016/0022-0531(71)90038-x. -/
theorem_wanted merton_infinite_horizon {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ItoSetup Ω d) (M : MertonMarket d) (γ δ x : ℝ) (v : Fin d → ℝ) (hγ : 0 < γ)
    (hδ : 0 < δ) (hx : 0 < x) (hv : IsMertonDirection M v) (hν : 0 < mertonRate M v γ δ) :
    (∀ c π X, (∀ T, 0 ≤ T → IsAdmissibleOn B M x T c π X) → HasFiniteUtilityInf B γ δ c →
      ∫ ω, pathUtilityInf γ δ (fun t => c t ω) ∂B.P ≤ mertonValue M v γ δ x) ∧
    ∃ X, (∀ T, 0 ≤ T → IsAdmissibleOn B M x T (fun t ω => mertonRate M v γ δ * X t ω)
        (fun t ω i => v i / γ * X t ω) X) ∧
      HasFiniteUtilityInf B γ δ (fun t ω => mertonRate M v γ δ * X t ω) ∧
      ∫ ω, pathUtilityInf γ δ (fun t => mertonRate M v γ δ * X t ω) ∂B.P =
        mertonValue M v γ δ x

/-- Finite-horizon path utility `∫_0^T e^(-δt) U(c t) dt + e^(-δT) U_T(X T)` with bequest
`ε^γ x^(1-γ)/(1-γ)` (`γ ≠ 1`) or `ε log x` (`γ = 1`). -/
noncomputable def pathUtilityFin (γ δ ε T : ℝ) (c X : ℝ → ℝ) : ℝ :=
  timeInt 0 T (fun t => Real.exp (-δ * t) * crra γ (c t)) + Real.exp (-δ * T) *
    (if γ = 1 then ε * Real.log (X T) else ε ^ γ * crra γ (X T))

/-- **Merton's finite-horizon rules.** With CRRA utility and matching CRRA bequest weight
`ε ≥ 0`, some policy `π = v X / γ`, `c t = a t X t` with deterministic rate `a` is admissible on
`[0, T]` and attains the maximal finite expected utility among admissible policies; terminal
wealth is required positive when `ε > 0`, and may vanish when `ε = 0`.
Sources: https://doi.org/10.2307/1926560, https://doi.org/10.1016/0022-0531(71)90038-x. -/
theorem_wanted merton_finite_horizon {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ItoSetup Ω d) (M : MertonMarket d) (γ δ ε T x : ℝ) (v : Fin d → ℝ) (hγ : 0 < γ)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hT : 0 < T) (hx : 0 < x) (hv : IsMertonDirection M v) :
    ∃ (a : ℝ → ℝ) (X : ℝ → Ω → ℝ),
      IsAdmissibleOn B M x T (fun t ω => a t * X t ω) (fun t ω i => v i / γ * X t ω) X ∧
      (0 < ε → ∀ ω, 0 < X T ω) ∧
      (∀ᵐ ω ∂B.P, Integrable (fun t => Real.exp (-δ * t) * crra γ (a t * X t ω))
        ((volume : Measure ℝ).restrict (Set.Icc 0 T))) ∧
      Integrable (fun ω => pathUtilityFin γ δ ε T (fun t => a t * X t ω) (fun t => X t ω))
        B.P ∧
      ∀ c π Y, IsAdmissibleOn B M x T c π Y → (0 < ε → ∀ ω, 0 < Y T ω) →
        (∀ᵐ ω ∂B.P, Integrable (fun t => Real.exp (-δ * t) * crra γ (c t ω))
          ((volume : Measure ℝ).restrict (Set.Icc 0 T))) →
        Integrable (fun ω => pathUtilityFin γ δ ε T (fun t => c t ω) (fun t => Y t ω)) B.P →
        ∫ ω, pathUtilityFin γ δ ε T (fun t => c t ω) (fun t => Y t ω) ∂B.P ≤
          ∫ ω, pathUtilityFin γ δ ε T (fun t => a t * X t ω) (fun t => X t ω) ∂B.P

/-- **Merton ratio and mutual fund separation.** With one risky asset, `v = Σ⁻¹(μ - r)` is
`(μ - r)/σ²`, so the optimal fraction is `(μ - r)/(γσ²)`; for all risk aversions the optimal
risky fractions `v / γ` are positive multiples of one vector.
Source: https://doi.org/10.1016/0022-0531(71)90038-x. -/
theorem_wanted merton_ratio_and_separation (M1 : MertonMarket 1) (w : Fin 1 → ℝ) {d : ℕ}
    (M : MertonMarket d) (v : Fin d → ℝ) (hv : IsMertonDirection M v) :
    (IsMertonDirection M1 w ↔ w 0 = (M1.mu 0 - M1.r) / M1.sigma 0 0 ^ 2) ∧
    ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ → ∃ k : ℝ, 0 < k ∧ ∀ i, v i / γ₁ = k * (v i / γ₂)

/-- Forward-rate model `f t T = f(0,T) + ∫_0^t α(s,T) ds + ∫_0^t σ_f(s,T) dW` on `[0, τ]`, with
`f` jointly measurable and adapted, `α`, `σ_f` bounded, progressive and continuous in `T`.
Source: Heath–Jarrow–Morton (1992), https://doi.org/10.2307/2951677. -/
structure ForwardRateModel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d) where
  tau : ℝ
  tau_nonneg : 0 ≤ tau
  f0 : ℝ → ℝ
  f0_cont : Continuous f0
  alpha : ℝ → ℝ → Ω → ℝ
  sigmaF : ℝ → ℝ → Ω → Fin d → ℝ
  f : ℝ → ℝ → Ω → ℝ
  f_meas : Measurable (fun p : ℝ × ℝ × Ω => f p.1 p.2.1 p.2.2)
  f_adapted : ∀ t T, @Measurable Ω ℝ (B.F t) _ (f t T)
  alpha_bdd : ∃ C, ∀ t T ω, |alpha t T ω| ≤ C
  sigmaF_bdd : ∃ C, ∀ t T ω i, |sigmaF t T ω i| ≤ C
  alpha_cont : ∀ t ω, Continuous fun T => alpha t T ω
  sigmaF_cont : ∀ t ω, Continuous fun T => sigmaF t T ω
  alpha_prog : ∀ T, ProgMeasurable B.F (fun t => alpha t T)
  sigmaF_prog : ∀ T, ProgMeasurable B.F (fun t => sigmaF t T)
  f_eq : ∀ T ∈ Set.Icc 0 tau, ∀ᵐ ω ∂B.P, ∀ t ∈ Set.Icc 0 T, f t T ω =
    f0 T + timeInt 0 t (fun s => alpha s T ω) + B.stochInt (fun s => sigmaF s T) t ω

/-- Discounted bond price `p(t,T)/B(t)` with `p(t,T) = exp(-∫_t^T f(t,u) du)` and
`B(t) = exp(∫_0^t f(s,s) ds)`. -/
noncomputable def discBond {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {B : ItoSetup Ω d}
    (m : ForwardRateModel B) (t T : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-timeInt t T (fun u => m.f t u ω)) / Real.exp (timeInt 0 t (fun s => m.f s s ω))

/-- `Q` with `dQ/dP = exp(∫_0^τ φ·dW - ½∫_0^τ|φ|²)`.
Source: https://doi.org/10.2307/2951677. -/
noncomputable def girsanovMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (B : ItoSetup Ω d)
    (φ : ℝ → Ω → Fin d → ℝ) (tau : ℝ) : Measure Ω :=
  B.P.withDensity fun ω => ENNReal.ofReal (Real.exp
    (B.stochInt φ tau ω - timeInt 0 tau (fun u => ∑ i, φ u ω i ^ 2) / 2))

/-- **Heath–Jarrow–Morton drift condition.** For bounded progressive `φ`, `Q` is a probability
measure equivalent to `P`, and all discounted bond prices are `Q`-martingales on `[0, T]` iff
`α(t,T) = σ_f(t,T)·(σ*(t,T) - φ_t)` for `T ∈ [t, τ]`, a.e. `t`, a.s., where
`σ*(t,T) = ∫_t^T σ_f(t,u) du`; then `W - ∫φ` is a `Q`-Brownian motion on `[0, τ]` and
`f t T = f(0,T) + ∫_0^t σ_f·σ* ds + ∫_0^t σ_f dW - ∫_0^t σ_f·φ ds`.
Source: Heath–Jarrow–Morton (1992), https://doi.org/10.2307/2951677. -/
theorem_wanted heathJarrowMorton_drift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ItoSetup Ω d) (m : ForwardRateModel B) (φ : ℝ → Ω → Fin d → ℝ)
    (hφ : ProgMeasurable B.F φ) (hφb : ∃ C, ∀ t ω i, |φ t ω i| ≤ C) :
    (IsProbabilityMeasure (girsanovMeasure B φ m.tau) ∧
      (girsanovMeasure B φ m.tau).AbsolutelyContinuous B.P ∧
      B.P.AbsolutelyContinuous (girsanovMeasure B φ m.tau)) ∧
    ((∀ T ∈ Set.Icc 0 m.tau, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        Integrable (discBond m t T) (girsanovMeasure B φ m.tau) ∧
        condExp (B.F s) (girsanovMeasure B φ m.tau) (discBond m t T)
          =ᵐ[girsanovMeasure B φ m.tau] discBond m s T) ↔
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Icc 0 m.tau)), ∀ᵐ ω ∂B.P,
        ∀ T ∈ Set.Icc t m.tau, m.alpha t T ω =
          ∑ i, m.sigmaF t T ω i * (timeInt t T (fun u => m.sigmaF t u ω i) - φ t ω i)) ∧
    ((∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Icc 0 m.tau)), ∀ᵐ ω ∂B.P,
        ∀ T ∈ Set.Icc t m.tau, m.alpha t T ω =
          ∑ i, m.sigmaF t T ω i * (timeInt t T (fun u => m.sigmaF t u ω i) - φ t ω i)) →
      IsBrownianMotionOn (girsanovMeasure B φ m.tau) B.F
        (fun t ω i => B.W t ω i - timeInt 0 t (fun s => φ s ω i)) m.tau ∧
      ∀ T ∈ Set.Icc 0 m.tau, ∀ᵐ ω ∂B.P, ∀ t ∈ Set.Icc 0 T, m.f t T ω = m.f0 T +
        timeInt 0 t (fun s => ∑ i, m.sigmaF s T ω i *
          timeInt s T (fun u => m.sigmaF s u ω i)) +
        B.stochInt (fun s => m.sigmaF s T) t ω -
        timeInt 0 t (fun s => ∑ i, m.sigmaF s T ω i * φ s ω i))

/-- Expected insider profit `E[(v - P(x + u)) x]` for order `x` given value `v`,
`u ~ N(0, σ_u²)`.
Source: Kyle (1985), https://doi.org/10.2307/1913210. -/
noncomputable def kyleProfit (su2 : ℝ) (P : ℝ → ℝ) (v x : ℝ) : ℝ :=
  ∫ z, (v - P (x + z)) * x ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal

/-- Kyle single-auction equilibrium for `v ~ N(p₀, Σ₀)` and independent `u ~ N(0, σ_u²)`:
integrable payoffs, `X` maximizes conditional expected profit for every `v`, and
`P(y) = E[v | y]`, i.e. `E[(v - P(y)) h(y)] = 0` for bounded measurable `h`, `y = X v + u`.
Source: Kyle (1985), https://doi.org/10.2307/1913210. -/
def IsKyleEquilibrium (p0 S0 su2 : ℝ) (X P : ℝ → ℝ) : Prop :=
  Measurable X ∧ Measurable P ∧
  (∀ x : ℝ, Integrable (fun z => P (x + z)) (ProbabilityTheory.gaussianReal 0 su2.toNNReal)) ∧
  Integrable (fun v : ℝ => ∫ z, |v - P (X v + z)| ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal)
    (ProbabilityTheory.gaussianReal p0 S0.toNNReal) ∧
  (∀ v x, kyleProfit su2 P v x ≤ kyleProfit su2 P v (X v)) ∧
  ∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
    ∫ v, ∫ z, (v - P (X v + z)) * h (X v + z) ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal
      ∂ProbabilityTheory.gaussianReal p0 S0.toNNReal = 0

/-- **Kyle linear equilibrium.** The unique linear equilibrium has `X v = β (v - p₀)`,
`P y = p₀ + λ y`, `β = (σ_u²/Σ₀)^(1/2)`, `λ = ½ (Σ₀/σ_u²)^(1/2)`; there the insider's expected
profit is `½ (Σ₀ σ_u²)^(1/2)`, `Var(v | y) = Σ₀ / 2` (tested against every bounded measurable
`h(y)`), and market depth is `1/λ = 2 (σ_u²/Σ₀)^(1/2)`.
Source: Kyle (1985), https://doi.org/10.2307/1913210. -/
theorem_wanted kyle_linear_equilibrium (p0 S0 su2 : ℝ) (hS : 0 < S0) (hs : 0 < su2) :
    (∀ a b m l : ℝ, IsKyleEquilibrium p0 S0 su2 (fun v => a + b * v) (fun y => m + l * y) ↔
      b = Real.sqrt (su2 / S0) ∧ l = Real.sqrt (S0 / su2) / 2 ∧ a = -(b * p0) ∧ m = p0) ∧
    ∫ v, kyleProfit su2 (fun y => p0 + Real.sqrt (S0 / su2) / 2 * y) v
        (Real.sqrt (su2 / S0) * (v - p0)) ∂ProbabilityTheory.gaussianReal p0 S0.toNNReal =
      Real.sqrt (S0 * su2) / 2 ∧
    (∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
      ∫ v, ∫ z, ((v - (p0 + Real.sqrt (S0 / su2) / 2 *
          (Real.sqrt (su2 / S0) * (v - p0) + z))) ^ 2 - S0 / 2) *
          h (Real.sqrt (su2 / S0) * (v - p0) + z)
        ∂ProbabilityTheory.gaussianReal 0 su2.toNNReal
        ∂ProbabilityTheory.gaussianReal p0 S0.toNNReal = 0) ∧
    1 / (Real.sqrt (S0 / su2) / 2) = 2 * Real.sqrt (su2 / S0)

end WantedExt.Economics.ContinuousTimePortfolioMicrostructureWanted
