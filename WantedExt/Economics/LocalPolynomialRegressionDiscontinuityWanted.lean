/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Probability.Statistics.RegressionDiscontinuity

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace MathlibExt.Economics.LocalPolynomialRegressionDiscontinuityWanted

noncomputable def kernel (κ : ℝ) (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then (Icc 0 κ).indicator k (-u) else (Icc 0 κ).indicator k u

noncomputable def bandwidthKernel (K : ℝ → ℝ) (h u : ℝ) : ℝ :=
  K (u / h) / h

noncomputable def regressor (p : ℕ) (x : ℝ) : Fin (p + 1) → ℝ :=
  fun j => x ^ j.val

noncomputable def unitVector (p : ℕ) (ν : Fin (p + 1)) : Fin (p + 1) → ℝ :=
  Pi.single ν 1

noncomputable def sideWeight (K : ℝ → ℝ) (right : Bool) (h x : ℝ) : ℝ :=
  if (if right then 0 ≤ x else x < 0) then bandwidthKernel K h x else 0

noncomputable def objective (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p : ℕ) (h : ℝ) (β : Fin (p + 1) → ℝ) : ℝ :=
  ∑ i, sideWeight K right h (X i) * (Y i - dotProduct (regressor p (X i)) β) ^ 2

def FitAvailable (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p : ℕ) (h : ℝ) : Prop :=
  0 < h ∧ ∃! β : Fin (p + 1) → ℝ, IsMinOn (objective n X Y K right p h) univ β

def FitFamily (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ) : Type :=
  (right : Bool) → (p : ℕ) → (h : ℝ) → FitAvailable n X Y K right p h →
    {β : Fin (p + 1) → ℝ // IsMinOn (objective n X Y K right p h) univ β}

noncomputable def FitFamily.derivativeEstimate {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (right : Bool) (p : ℕ)
    (ν : Fin (p + 1)) (h : ℝ) (H : FitAvailable n X Y K right p h) : ℝ :=
  (ν.val.factorial : ℝ) * dotProduct (unitVector p ν) (F right p h H).val

noncomputable def FitFamily.meanEstimate {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (right : Bool) (p : ℕ)
    (h : ℝ) (H : FitAvailable n X Y K right p h) : ℝ :=
  F.derivativeEstimate right p 0 h H

noncomputable def FitFamily.rdEstimate {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (p : ℕ) (ν : Fin (p + 1))
    (h : ℝ) (H : ∀ right, FitAvailable n X Y K right p h) : ℝ :=
  F.derivativeEstimate true p ν h (H true) -
    F.derivativeEstimate false p ν h (H false)

noncomputable def FitFamily.sharpRDEstimate {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (h : ℝ)
    (H : ∀ right, FitAvailable n X Y K right 1 h) : ℝ :=
  F.rdEstimate 1 0 h H

noncomputable def weights (n : ℕ) (X : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => sideWeight K right h (X i))

noncomputable def design (n : ℕ) (X : Fin n → ℝ) (p : ℕ)
    (h : ℝ) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  fun i => regressor p (X i / h)

noncomputable def scaledPower (n : ℕ) (X : Fin n → ℝ) (r : ℕ)
    (h : ℝ) : Fin n → ℝ :=
  fun i => (X i / h) ^ r

noncomputable def gram (n : ℕ) (X : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p : ℕ) (h : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (1 / (n : ℝ)) • ((design n X p h).transpose * weights n X K right h * design n X p h)

noncomputable def moment (n : ℕ) (X : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p r : ℕ) (h : ℝ) : Fin (p + 1) → ℝ :=
  (1 / (n : ℝ)) •
    (((design n X p h).transpose * weights n X K right h).mulVec (scaledPower n X r h))

noncomputable def biasConstant (n : ℕ) (_hn : 0 < n) (X : Fin n → ℝ)
    (K : ℝ → ℝ) (right : Bool) (p : ℕ) (ν : Fin (p + 1)) (r : ℕ)
    (h : ℝ) (_hh : 0 < h) (_hΓ : IsUnit (gram n X K right p h).det) : ℝ :=
  (ν.val.factorial : ℝ) * dotProduct (unitVector p ν)
    ((gram n X K right p h)⁻¹.mulVec (moment n X K right p r h))

structure BiasCorrectionAvailable (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ)
    (p q : ℕ) (h b : ℝ) : Prop where
  mainFits : ∀ right, FitAvailable n X Y K right p h
  pilotFits : ∀ right, FitAvailable n X Y K right q b
  invertible : ∀ right, IsUnit (gram n X K right p h).det

noncomputable def FitFamily.correctionBias {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (hn : 0 < n) (p q : ℕ) (hpq : p < q)
    (h b : ℝ) (H : BiasCorrectionAvailable n X Y K p q h b) : ℝ :=
  let j : Fin (q + 1) := ⟨p + 1, Nat.succ_lt_succ hpq⟩
  (F true q b (H.pilotFits true)).val j *
      biasConstant n hn X K true p 0 (p + 1) h (H.mainFits true).1 (H.invertible true) -
    (F false q b (H.pilotFits false)).val j *
      biasConstant n hn X K false p 0 (p + 1) h (H.mainFits false).1 (H.invertible false)

noncomputable def FitFamily.biasCorrectedEstimate {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (hn : 0 < n) (p q : ℕ) (hpq : p < q)
    (h b : ℝ) (H : BiasCorrectionAvailable n X Y K p q h b) : ℝ :=
  F.rdEstimate p 0 h H.mainFits - h ^ (p + 1) * F.correctionBias hn p q hpq h b H

noncomputable def FitFamily.sharpRDBias {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (hn : 0 < n) (h b : ℝ)
    (H : BiasCorrectionAvailable n X Y K 1 2 h b) : ℝ :=
  F.correctionBias hn 1 2 (by decide) h b H

noncomputable def FitFamily.sharpRDBiasCorrectedEstimate {n : ℕ} {X Y : Fin n → ℝ}
    {K : ℝ → ℝ} (F : FitFamily n X Y K) (hn : 0 < n) (h b : ℝ)
    (H : BiasCorrectionAvailable n X Y K 1 2 h b) : ℝ :=
  F.sharpRDEstimate h H.mainFits - h ^ 2 * F.sharpRDBias hn h b H

noncomputable def sharpRDTarget {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ) {m₀ m₁ : ℝ → ℝ}
    (h₀ : μ[Y₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₀ ∘ X)
    (h₁ : μ[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₁ ∘ X)
    (hc₀ : ContinuousAt m₀ 0) (hc₁ : ContinuousAt m₁ 0)
    (hsuppR : ∀ ε > 0, μ (X ⁻¹' Ioo 0 ε) ≠ 0)
    (hsuppL : ∀ ε > 0, μ (X ⁻¹' Ioo (-ε) 0) ≠ 0) {r : ℝ → ℝ}
    (hver : μ[MathlibExt.Probability.Causality.observed (X ⁻¹' Ici 0) Y₀ Y₁ |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] r ∘ X)
    {Lr Ll : ℝ} (hLr : Tendsto r (𝓝[>] 0) (𝓝 Lr)) (hLl : Tendsto r (𝓝[<] 0) (𝓝 Ll)) :
    {τ : ℝ // τ = m₁ 0 - m₀ 0} :=
  ⟨Lr - Ll, MathlibExt.Probability.Statistics.RegressionDiscontinuity.sharpRD_identification
    hX hY₀ hY₁ h₀ h₁ hc₀ hc₁ (by simpa using hsuppR) (by simpa using hsuppL)
    hver hLr hLl⟩

/--
**Local polynomial estimators at a regression-discontinuity cutoff.** For real data
`X, Y : Fin n → ℝ`, with `n > 0`, and `κ > 0`, let `k` be nonnegative and bounded on
`[0, κ]`. Extend `k` by zero and reflect it to obtain `K(u) = k(-u)` for `u < 0`
and `K(u) = k(u)` for `u ≥ 0`; set `K_h(u) = K(u / h) / h` for `h > 0`.
The returned `FitFamily` supplies, for each side, order `p : ℕ`, and positive bandwidth,
the unique minimizer `β̂` of `∑ i, 1{X_i on that side} (Y_i - r_p(X_i)'β)^2 K_h(X_i)`,
whenever it exists uniquely. Here `r_p(x) = (1, x, …, x^p)'`; `true` is the right
side `X_i ≥ 0` and `false` is the left side `X_i < 0`.

Its `derivativeEstimate` is `μ̂^(ν) = ν! e_ν'β̂` for `ν ≤ p`; `meanEstimate` is its
`ν = 0` specialization. Its `rdEstimate` is `τ̂_(ν,p) = μ̂_+^(ν) - μ̂_-^(ν)`;
`sharpRDEstimate` is `τ̂_(0,1)`, the difference of the local-linear intercepts.
The population target is the jump `Lr - Ll = m₁(0) - m₀(0)` in `sharpRDTarget`,
which uses the proved `sharpRD_identification` under its finite-measure, conditional-mean,
continuity, two-sided support and one-sided-limit hypotheses.

With `W` diagonal with the side weights, `X_p` having rows `r_p(X_i / h)'`, and
`S_r(i) = (X_i / h)^r`, `gram` is `Γ = X_p' W X_p / n` and `moment` is
`ϑ_r = X_p' W S_r / n`. For invertible `Γ`, `biasConstant` is
`B_(±,ν,p,r) = ν! e_ν' Γ⁻¹ ϑ_r`. For `p < q` and a positive pilot bandwidth `b`,
`biasCorrectedEstimate` is
`τ̂_(0,p) - h^(p+1) [β̂_(+,q)(b)_(p+1) B_(+,0,p,p+1)
                   - β̂_(-,q)(b)_(p+1) B_(-,0,p,p+1)]`.
It requires unique main and pilot fits and invertible main Gram matrices.
At `(p,q) = (1,2)`, `sharpRDBiasCorrectedEstimate` is
`τ̂_SRD(h) - h² sharpRDBias(h,b)`, exactly the same specialization; the quadratic
coefficient used in `sharpRDBias` is half the fitted second derivative.
Bias correction here is defined only for `ν = 0`.

Source: S. Calonico, M. D. Cattaneo and R. Titiunik,
"Robust nonparametric confidence intervals for regression-discontinuity designs",
Econometrica 82(6):2295–2326 (2014), Section 2 and Appendix A.1–A.2,
https://doi.org/10.3982/ECTA11757.
-/
def_wanted localPolynomialEstimators (n : ℕ) (_hn : 0 < n) (X Y : Fin n → ℝ)
    (κ : ℝ) (_hκ : 0 < κ) (k : ℝ → ℝ)
    (_hk_nonneg : ∀ u ∈ Icc 0 κ, 0 ≤ k u) (_hk_bounded : BddAbove (k '' Icc 0 κ)) :
    FitFamily n X Y (kernel κ k)

end MathlibExt.Economics.LocalPolynomialRegressionDiscontinuityWanted
