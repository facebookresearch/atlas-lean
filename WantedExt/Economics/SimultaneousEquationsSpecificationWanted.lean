/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Simultaneous equations identification and the Hausman specification test

The Koopmans–Rubin–Leipnik rank and order conditions for identification of one structural
equation of a linear simultaneous equations model, and Hausman's theorem on the asymptotic law
of the difference between an efficient and a robust estimator.
-/

@[expose] public section

namespace WantedExt.Economics.SimultaneousEquationsSpecificationWanted

open MeasureTheory ProbabilityTheory Filter Matrix

/-- **Linear simultaneous equations model.** The structure `B y_t + Γ x_t = u_t` with `G`
endogenous and `K` exogenous variables, `B` nonsingular and disturbance covariance
`Σ = E[u_t u_tᵀ | x_t]` positive definite. Source: T. C. Koopmans, Identification Problems in
Economic Model Construction, Econometrica 17(2) (1949), https://doi.org/10.2307/1905689 -/
structure LinearSEM (G K : ℕ) where
  /-- The `G × G` coefficient matrix `B` of the endogenous variables. -/
  B : Matrix (Fin G) (Fin G) ℝ
  /-- The `G × K` coefficient matrix `Γ` of the exogenous variables. -/
  Γ : Matrix (Fin G) (Fin K) ℝ
  /-- The disturbance covariance matrix `Σ`. -/
  Sigma : Matrix (Fin G) (Fin G) ℝ
  /-- `B` is nonsingular. -/
  det_B_ne_zero : B.det ≠ 0
  /-- `Σ` is positive definite. -/
  posDef_Sigma : Sigma.PosDef

/-- The structural coefficient matrix `A = [B Γ]`, whose row `i` is `a_i`, the coefficients of
equation `i` on `(y, x)`. Source: https://doi.org/10.2307/1905689 -/
def LinearSEM.coef {G K : ℕ} (s : LinearSEM G K) : Matrix (Fin G) (Fin G ⊕ Fin K) ℝ :=
  Matrix.of fun i v => Sum.elim (s.B i) (s.Γ i) v

/-- The second-moment matrix `E[a bᵀ]`, with entries `∫ a_i b_j dP`.
Source: https://doi.org/10.2307/1905689 -/
noncomputable def crossMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (a : Ω → Fin m → ℝ) (b : Ω → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, a ω i * b ω j ∂P

/-- The structural disturbance `u = B y + Γ x` of `s` at the observables `(x, y)`.
Source: https://doi.org/10.2307/1905689 -/
def structuralError {Ω : Type*} {G K : ℕ} (s : LinearSEM G K) (x : Ω → Fin K → ℝ)
    (y : Ω → Fin G → ℝ) (ω : Ω) : Fin G → ℝ :=
  s.B.mulVec (y ω) + s.Γ.mulVec (x ω)

/-- `s` generates the observables `(x, y)` under `P`: `x`, `y` are measurable and square
integrable, `E[x xᵀ]` is nonsingular, and `u = B y + Γ x` satisfies `E[u | x] = 0` and
`E[u uᵀ | x] = Σ`, stated as `∫_A u = 0` and `∫_A u uᵀ = Σ P(A)` for every `A ∈ σ(x)`.
Source: https://doi.org/10.2307/1905689 -/
def IsSEMData {Ω : Type*} [MeasurableSpace Ω] {G K : ℕ} (s : LinearSEM G K)
    (P : Measure Ω) (x : Ω → Fin K → ℝ) (y : Ω → Fin G → ℝ) : Prop :=
  Measurable x ∧ Measurable y ∧ (∀ a, Integrable (fun ω => x ω a ^ 2) P) ∧
    (∀ g, Integrable (fun ω => y ω g ^ 2) P) ∧ (crossMoment P x x).det ≠ 0 ∧
    ∀ A : Set Ω, @MeasurableSet Ω (MeasurableSpace.comap x inferInstance) A → ∀ g h,
      integral (P.restrict A) (fun ω => structuralError s x y ω g) = 0 ∧
      integral (P.restrict A)
          (fun ω => structuralError s x y ω g * structuralError s x y ω h) =
        s.Sigma g h * (P A).toReal

/-- `(Π, Ω)` is the reduced form of `s`: `Π = -B⁻¹Γ` and `Ω = B⁻¹ΣB⁻ᵀ`, written without
inverses as `B Π = -Γ` and `B Ω Bᵀ = Σ`. Source: https://doi.org/10.2307/1905689 -/
def LinearSEM.IsReducedForm {G K : ℕ} (s : LinearSEM G K) (P : Matrix (Fin G) (Fin K) ℝ)
    (Ω : Matrix (Fin G) (Fin G) ℝ) : Prop :=
  s.B * P = -s.Γ ∧ s.B * Ω * s.Bᵀ = s.Sigma

/-- Two structures are observationally equivalent when they imply the same reduced form
`(Π, Ω)`; the main theorem shows this holds exactly when they rationalize the same observables.
Source: https://doi.org/10.2307/1905689 -/
def ObservationallyEquivalent {G K : ℕ} (s s' : LinearSEM G K) : Prop :=
  ∃ P Ω, s.IsReducedForm P Ω ∧ s'.IsReducedForm P Ω

/-- Equation `i` of `s` is identified under the restrictions `a_i Φ = 0` and the normalization
`ν · a_i = 1`: every observationally equivalent structure whose row `i` satisfies both has the
same row `i`. No restriction is placed on `Σ` or on other equations.
Source: https://doi.org/10.2307/1905689 -/
def EquationIdentified {G K : ℕ} {ι : Type*} (s : LinearSEM G K) (i : Fin G)
    (Φ : Matrix (Fin G ⊕ Fin K) ι ℝ) (ν : Fin G ⊕ Fin K → ℝ) : Prop :=
  ∀ s' : LinearSEM G K, ObservationallyEquivalent s s' →
    Matrix.vecMul (s'.coef i) Φ = 0 → ∑ v, ν v * s'.coef i v = 1 → s'.coef i = s.coef i

/-- The exclusion restriction matrix of an equation that includes the endogenous variables in
`S₁` and the exogenous variables in `T₁`: one standard basis column for each excluded variable,
so `a Φ = 0` says every excluded coefficient is zero. Source: https://doi.org/10.2307/1905689 -/
def exclusionMatrix {G K : ℕ} (S₁ : Finset (Fin G)) (T₁ : Finset (Fin K)) :
    Matrix (Fin G ⊕ Fin K) ({j : Fin G // j ∉ S₁} ⊕ {k : Fin K // k ∉ T₁}) ℝ :=
  Matrix.of fun v c => if v = Sum.map Subtype.val Subtype.val c then 1 else 0

/-- The reduced-form block `Π₁₂`: rows of the included endogenous variables `S₁`, columns of
the excluded exogenous variables. Source: https://doi.org/10.2307/1905689 -/
def reducedFormBlock12 {G K : ℕ} (S₁ : Finset (Fin G)) (T₁ : Finset (Fin K))
    (P : Matrix (Fin G) (Fin K) ℝ) : Matrix {j : Fin G // j ∈ S₁} {k : Fin K // k ∉ T₁} ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- **Koopmans–Rubin–Leipnik rank and order conditions.** If `s` generates `(x, y)`, its
reduced form is determined by the law of the observables (`Π E[x xᵀ] = E[y xᵀ]`,
`Ω = E[v vᵀ]` with `v = y - Π x`), and `s'` is observationally equivalent to `s` iff `s'`
generates the same `(x, y)`. Let equation `i` satisfy `a_i Φ = 0` with `Φ` of rank `R` and the
normalization `ν · a_i = 1`. Then it is identified iff `rank (A Φ) = G - 1`, and identification
implies the order condition `R ≥ G - 1`. Under exclusions with `G₁ = |S₁|` included endogenous
and `K₁ = |T₁|` included exogenous variables, identification implies `K - K₁ ≥ G₁ - 1`, and it
holds iff `rank Π₁₂ = G₁ - 1`. Sources: https://doi.org/10.2307/1905689; Koopmans, Rubin and
Leipnik, Cowles Commission Monograph 10 (1950). -/
theorem_wanted koopmans_rubin_leipnik_rank_order_conditions {Ω : Type*} [MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] {G K R : ℕ} (s : LinearSEM G K)
    (x : Ω → Fin K → ℝ) (y : Ω → Fin G → ℝ) (i : Fin G)
    (Φ : Matrix (Fin G ⊕ Fin K) (Fin R) ℝ) (ν : Fin G ⊕ Fin K → ℝ) :
    (IsSEMData s Pr x y →
      (∀ P Om, s.IsReducedForm P Om → P * crossMoment Pr x x = crossMoment Pr y x ∧
        Om = crossMoment Pr (fun ω => y ω - P.mulVec (x ω)) (fun ω => y ω - P.mulVec (x ω)))
      ∧ ∀ s' : LinearSEM G K, ObservationallyEquivalent s s' ↔ IsSEMData s' Pr x y) ∧
    (∑ v, ν v * s.coef i v = 1 →
      ((Φ.rank = R → Matrix.vecMul (s.coef i) Φ = 0 →
          ((EquationIdentified s i Φ ν ↔ (s.coef * Φ).rank = G - 1) ∧
            (EquationIdentified s i Φ ν → G - 1 ≤ R))) ∧
        ∀ (S₁ : Finset (Fin G)) (T₁ : Finset (Fin K)),
          Matrix.vecMul (s.coef i) (exclusionMatrix S₁ T₁) = 0 →
            (EquationIdentified s i (exclusionMatrix S₁ T₁) ν →
              S₁.card - 1 ≤ K - T₁.card) ∧
            ∀ P Om, s.IsReducedForm P Om →
              (EquationIdentified s i (exclusionMatrix S₁ T₁) ν ↔
                (reducedFormBlock12 S₁ T₁ P).rank = S₁.card - 1)))

/-- Convergence in distribution of measurable `X_n`: `E f(X_n) → ∫ f dμ` for every bounded
continuous `f`. Source: J. A. Hausman, Specification Tests in Econometrics, Econometrica 46(6)
(1978), https://doi.org/10.2307/1913827 -/
def ConvergesInDistribution {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) (μ : Measure E) : Prop :=
  (∀ n, Measurable (X n)) ∧ ∀ f : BoundedContinuousFunction E ℝ,
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (nhds (∫ x, f x ∂μ))

/-- Convergence in probability: `P(|X_n - c| ≥ ε) → 0` for every `ε > 0`.
Source: https://doi.org/10.2307/1913827 -/
def TendstoInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - c|}) atTop (nhds 0)

/-- `μ = N(0, V)` for positive semidefinite `V`: every linear form `x ↦ tᵀx` has law
`N(0, tᵀ V t)` (Cramér–Wold). Source: https://doi.org/10.2307/1913827 -/
def IsCenteredGaussian {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ)) (V : Matrix ι ι ℝ) :
    Prop :=
  V.PosSemidef ∧ ∀ t : ι → ℝ, μ.map (fun x => ∑ j, t j * x j) =
    gaussianReal 0 (∑ i, ∑ j, t i * V i j * t j).toNNReal

/-- `μ = χ²_r`: the law of `‖Z‖²` for `Z ~ N(0, I_r)`.
Source: https://doi.org/10.2307/1913827 -/
def IsChiSquared (μ : Measure ℝ) (r : ℕ) : Prop :=
  ∃ ν : Measure (Fin r → ℝ), IsCenteredGaussian ν (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    μ = ν.map (fun z => ∑ i, z i ^ 2)

/-- `W = M⁺`, the Moore–Penrose inverse: `MWM = M`, `WMW = W`, `(MW)ᵀ = MW`, `(WM)ᵀ = WM`.
Source: https://doi.org/10.2307/1913827 -/
def IsMoorePenroseInverse {k : ℕ} (M W : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  M * W * M = M ∧ W * M * W = W ∧ (M * W)ᵀ = M * W ∧ (W * M)ᵀ = W * M

/-- The block covariance matrix `[[V₀, C], [Cᵀ, V₁]]`.
Source: https://doi.org/10.2307/1913827 -/
def jointCov {k : ℕ} (V0 C V1 : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.of fun a b =>
    Sum.elim (fun i => Sum.elim (V0 i) (C i) b) (fun i => Sum.elim (Cᵀ i) (V1 i) b) a

/-- The Hausman statistic `H = n q̂ᵀ W q̂` with `q̂ = β̂₁ - β̂₀` and weight `W`.
Source: https://doi.org/10.2307/1913827 -/
noncomputable def hausmanStat {k : ℕ} (n : ℕ) (q : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) :
    ℝ :=
  (n : ℝ) * ∑ a, ∑ b, q a * W a b * q b

/-- **Hausman specification test.** Under `H₀` (both estimators consistent; under `H₁` only
`β̂₁` is, and `β̂₀` is inconsistent), suppose `√n (β̂₀ - β, β̂₁ - β) →d N(0, [[V₀, C], [Cᵀ, V₁]])`
and `β̂₀` is efficient: for every `M`, any asymptotic variance `W` of `β̂₀ + M q̂`,
`q̂ = β̂₁ - β̂₀`, satisfies `W ⪰ V₀`. Then `C = V₀`, `√n q̂ →d N(0, V₁ - V₀)`, and if
`V̂₀ →p V₀`, `V̂₁ →p V₁` and `rank (V̂₁ - V̂₀) = rank (V₁ - V₀) = r` with probability tending
to one, `H = n q̂ᵀ (V̂₁ - V̂₀)⁺ q̂ →d χ²_r`. When `V₁ - V₀` is nonsingular, `r = k` and the
ordinary inverse may be used. Source: https://doi.org/10.2307/1913827 -/
theorem_wanted hausman_specification_test {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (β : Fin k → ℝ) (b0 b1 : ℕ → Ω → Fin k → ℝ)
    (V0 V1 C : Matrix (Fin k) (Fin k) ℝ) :
    (∀ n, Measurable (b0 n)) → (∀ n, Measurable (b1 n)) → V0ᵀ = V0 → V1ᵀ = V1 →
    (∃ ν, IsCenteredGaussian ν (jointCov V0 C V1) ∧ ConvergesInDistribution P
      (fun n ω => Sum.elim (Real.sqrt n • (b0 n ω - β)) (Real.sqrt n • (b1 n ω - β))) ν) →
    (∀ (M W : Matrix (Fin k) (Fin k) ℝ) (ν : Measure (Fin k → ℝ)), Wᵀ = W →
      IsCenteredGaussian ν W → ConvergesInDistribution P
        (fun n ω => Real.sqrt n • (b0 n ω + M.mulVec (b1 n ω - b0 n ω) - β)) ν →
      (W - V0).PosSemidef) →
    C = V0 ∧
      (∃ ν, IsCenteredGaussian ν (V1 - V0) ∧
        ConvergesInDistribution P (fun n ω => Real.sqrt n • (b1 n ω - b0 n ω)) ν) ∧
      ∀ (V0h V1h Wh : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ),
        (∀ n a b, Measurable (fun ω => V0h n ω a b)) →
        (∀ n a b, Measurable (fun ω => V1h n ω a b)) →
        (∀ n a b, Measurable (fun ω => Wh n ω a b)) →
        (∀ a b, TendstoInProbability P (fun n ω => V0h n ω a b) (V0 a b)) →
        (∀ a b, TendstoInProbability P (fun n ω => V1h n ω a b) (V1 a b)) →
        ((Tendsto (fun n => P {ω | (V1h n ω - V0h n ω).rank = (V1 - V0).rank}) atTop
            (nhds 1) →
          (∀ n ω, IsMoorePenroseInverse (V1h n ω - V0h n ω) (Wh n ω)) →
          ∃ μ, IsChiSquared μ (V1 - V0).rank ∧ ConvergesInDistribution P
            (fun n ω => hausmanStat n (b1 n ω - b0 n ω) (Wh n ω)) μ) ∧
        ((V1 - V0).det ≠ 0 →
          (∀ n ω, (V1h n ω - V0h n ω).det ≠ 0 → (V1h n ω - V0h n ω) * Wh n ω = 1) →
          ∃ μ, IsChiSquared μ k ∧ ConvergesInDistribution P
            (fun n ω => hausmanStat n (b1 n ω - b0 n ω) (Wh n ω)) μ))

end WantedExt.Economics.SimultaneousEquationsSpecificationWanted
