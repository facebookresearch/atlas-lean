/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.Model
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Domains.Biology.Biophysics.HodgkinHuxleyCurrent
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.ComparisonBounds
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Local exponential stability of the SIRS epidemic population game under the logit rule

Draft.
-/

@[expose] public section

open Set Filter Real Matrix
open scoped Topology

namespace Domains.Biology.Epidemiology.EpidemicPopulationGamePBR

open MathlibExt.GameTheory.PerturbedBestResponse
open MathlibExt.Biology.Biophysics.HodgkinHuxleyCurrent (quartic hurwitz3 re_neg_of_quartic_eq_zero)

/-! ### A `4 × 4` matrix and its characteristic quartic -/

-- The pattern of the Jacobian of the reduced closed loop in the coordinates `(I, R, q, 𝓑)`.
def jacPattern (k m γ ω g₁ g₂ E f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-k, -k, 0, m; γ, -ω, 0, 0; g₁, g₂, 0, -E; 0, 0, f, -1]

theorem det_jacPattern (k m γ ω g₁ g₂ E f : ℝ) (μ : ℂ) :
    (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) μ -
        (jacPattern k m γ ω g₁ g₂ E f).map (algebraMap ℝ ℂ)).det =
      quartic (1 + k + ω) (k * (ω + γ) + k + ω + f * E)
        (k * (ω + γ) + f * E * (k + ω) - f * m * g₁)
        (f * E * k * (ω + γ) - f * m * (g₁ * ω + γ * g₂)) μ := by
  have hM : algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) μ -
      (jacPattern k m γ ω g₁ g₂ E f).map (algebraMap ℝ ℂ) =
      !![μ + k, (k : ℂ), 0, -m; -γ, μ + ω, 0, 0; -g₁, -g₂, μ, (E : ℂ); 0, 0, -f, μ + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacPattern, Matrix.algebraMap_matrix_apply]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, quartic]
  ring

-- Routh–Hurwitz for the pattern: positive coefficients `c₁, c₃, c₄` and `Δ₃ > 0`.
theorem isHurwitz_jacPattern {k m γ ω g₁ g₂ E f : ℝ}
    (h₁ : 0 < 1 + k + ω) (h₃ : 0 < k * (ω + γ) + f * E * (k + ω) - f * m * g₁)
    (h₄ : 0 < f * E * k * (ω + γ) - f * m * (g₁ * ω + γ * g₂))
    (hH : 0 < hurwitz3 (1 + k + ω) (k * (ω + γ) + k + ω + f * E)
      (k * (ω + γ) + f * E * (k + ω) - f * m * g₁)
      (f * E * k * (ω + γ) - f * m * (g₁ * ω + γ * g₂))) :
    (jacPattern k m γ ω g₁ g₂ E f).IsHurwitz := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    det_jacPattern] at hμ
  exact re_neg_of_quartic_eq_zero h₁ h₃ h₄ hH hμ

/-! ### The derivative of the mean transmission rate of the logit choice -/

-- `q ↦ β ⬝ᵥ softmax ((q β + p₀) / μ)` has derivative `(∑ βᵢ² sᵢ - (∑ βᵢ sᵢ)²) / μ`.
theorem hasDerivAt_dotProduct_softmax {n : ℕ} [NeZero n] (β p₀ : Fin n → ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (q : ℝ) :
    HasDerivAt (fun q' : ℝ => β ⬝ᵥ Real.softmax (fun i => (q' * β i + p₀ i) / μ))
      ((∑ i, β i ^ 2 * Real.softmax (fun i => (q * β i + p₀ i) / μ) i -
        (∑ i, β i * Real.softmax (fun i => (q * β i + p₀ i) / μ) i) ^ 2) / μ) q := by
  set e : ℝ → Fin n → ℝ := fun q' i => Real.exp ((q' * β i + p₀ i) / μ) with he
  have hD : ∀ q', 0 < ∑ j, e q' j := fun q' =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hei : ∀ i, HasDerivAt (fun q' => e q' i) (β i / μ * e q i) q := by
    intro i
    have h1 : HasDerivAt (fun q' : ℝ => (q' * β i + p₀ i) / μ) (β i / μ) q := by
      have := (((hasDerivAt_id q).mul_const (β i)).add_const (p₀ i)).div_const μ
      simpa using this
    have := h1.exp
    convert this using 1
    simp only [e]; ring
  have hN : HasDerivAt (fun q' => ∑ i, β i * e q' i) (∑ i, β i * (β i / μ * e q i)) q :=
    HasDerivAt.fun_sum fun i _ => (hei i).const_mul (β i)
  have hDd : HasDerivAt (fun q' => ∑ j, e q' j) (∑ j, β j / μ * e q j) q :=
    HasDerivAt.fun_sum fun j _ => hei j
  have hquot := hN.div hDd (hD q).ne'
  have hfun : (fun q' : ℝ => β ⬝ᵥ Real.softmax (fun i => (q' * β i + p₀ i) / μ)) =
      fun q' => (∑ i, β i * e q' i) / ∑ j, e q' j := by
    ext q'
    simp only [dotProduct, Real.softmax, e, Finset.sum_div, mul_div_assoc]
  rw [hfun]
  convert hquot using 1
  have hD0 := (hD q).ne'
  simp only [Real.softmax]
  set D := ∑ j, e q j with hDdef
  have s1 : ∑ x, β x ^ 2 * (e q x / D) = (∑ x, β x ^ 2 * e q x) / D := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  have s2 : ∑ x, β x * (e q x / D) = (∑ x, β x * e q x) / D := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  have s3 : ∑ x, β x * (β x / μ * e q x) = (∑ x, β x ^ 2 * e q x) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  have s4 : ∑ x, β x / μ * e q x = (∑ x, β x * e q x) / μ := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  change (∑ x, β x ^ 2 * (e q x / D) - (∑ x, β x * (e q x / D)) ^ 2) / μ =
    ((∑ x, β x * (β x / μ * e q x)) * D - (∑ x, β x * e q x) * ∑ x, β x / μ * e q x) / D ^ 2
  rw [s1, s2, s3, s4]
  field_simp

/-! ### The reduced closed loop for the logit rule -/

section Reduced

variable {n : ℕ} [NeZero n]

-- The closed loop for the logit rule in the coordinates `(I, R, q, 𝓑)`: it is closed, as the
-- population state enters the other equations only through `𝓑 = β⃗ ⬝ᵥ x`.
noncomputable def reducedField (P : Parameters n) (μ : ℝ) (Z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(Z 3 * (1 - Z 0 - Z 1) - P.σ) * Z 0, P.γ * Z 0 - P.ω * Z 1, P.plannerRate (Z 0) (Z 1) (Z 3),
    P.β ⬝ᵥ Real.softmax (fun i => (Z 2 * P.β i + P.payoffBase i) / μ) - Z 3]

-- The equilibrium `(Ī, R̄, q̄, β̄)`.
noncomputable def reducedEq (P : Parameters n) (qbar : ℝ) : Fin 4 → ℝ :=
  ![P.Ibar, (1 - P.η) * (1 - P.σ / P.βbar), qbar, P.βbar]

-- The slope `f = (∑ βᵢ² x̄ᵢ - β̄²) / μ` of `q ↦ β⃗ ⬝ᵥ C(q β⃗ + p₀)` at `q̄`.
noncomputable def slope (P : Parameters n) (μ qbar : ℝ) : ℝ :=
  (∑ i, P.β i ^ 2 * Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) i -
    (∑ i, P.β i * Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) i) ^ 2) / μ

-- The Jacobian of `reducedField` at the equilibrium.
noncomputable def reducedJac (P : Parameters n) (μ qbar : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  jacPattern (P.η * (P.βbar - P.σ)) (P.σ * P.η * (P.βbar - P.σ) / P.βbar ^ 2) P.γ P.ω
    (P.κ * P.σ / (P.βbar - P.σ)) (P.κ * P.σ * (1 - P.η) / P.γ)
    (P.κ * (P.σ ^ 2 / P.βbar ^ 2) * (P.η / (P.βbar - P.σ) + (1 - P.η) ^ 2 / P.γ) +
      P.κ * P.υ ^ 2) (slope P μ qbar)

theorem hasFDerivAt_reducedField {P : Parameters n} {μ qbar : ℝ} (hμ : μ ≠ 0)
    (hγ : 0 < P.γ) (hω : 0 < P.ω) (hσβ : P.σ < P.βbar) (hβbar : 0 < P.βbar) :
    HasFDerivAt (reducedField P μ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (reducedJac P μ qbar)))
      (reducedEq P qbar) := by
  set Z₀ := reducedEq P qbar with hZ₀
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hη1 : P.η < 1 := by
    rw [Parameters.η, div_lt_one (by linarith)]; linarith
  have hβσ : 0 < P.βbar - P.σ := by linarith
  have hI : 0 < P.Ibar := by
    rw [Parameters.Ibar]
    exact mul_pos hη0 (by rw [sub_pos, div_lt_one hβbar]; exact hσβ)
  have hZ0 : Z₀ 0 = P.Ibar := rfl
  have hZ1 : Z₀ 1 = (1 - P.η) * (1 - P.σ / P.βbar) := rfl
  have hZ2 : Z₀ 2 = qbar := rfl
  have hZ3 : Z₀ 3 = P.βbar := rfl
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · -- `I`
    have h := (((hasFDerivAt_apply (𝕜 := ℝ) 3 Z₀).mul (((hasFDerivAt_const (1 : ℝ) Z₀).sub
      (hasFDerivAt_apply 0 Z₀)).sub (hasFDerivAt_apply 1 Z₀))).sub_const P.σ).mul
      (hasFDerivAt_apply 0 Z₀)
    refine (h.congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp [reducedJac, jacPattern, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hZ0, hZ1, hZ3, Parameters.Ibar]
    simp only [Parameters.η]
    field_simp
    ring
  · -- `R`
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 Z₀).const_mul P.γ).sub
      ((hasFDerivAt_apply 1 Z₀).const_mul P.ω)
    refine (h.congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp [reducedJac, jacPattern, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  · -- `q`
    have hB3 : Z₀ 3 ≠ 0 := by rw [hZ3]; exact hβbar.ne'
    have hIhat0 : 0 < P.η * (1 - P.σ / Z₀ 3) := by
      rw [hZ3]; exact mul_pos hη0 (by rw [sub_pos, div_lt_one hβbar]; exact hσβ)
    have hfd := (((hasDerivAt_const (Z₀ 3) (1 : ℝ)).sub
      ((hasDerivAt_const (Z₀ 3) P.σ).div (hasDerivAt_id (Z₀ 3)) hB3)))
    have hfrac := hfd.comp_hasFDerivAt Z₀ (hasFDerivAt_apply (𝕜 := ℝ) 3 Z₀)
    have hIh := hfrac.const_mul P.η
    have hRh := hfrac.const_mul (1 - P.η)
    have hlogI := (hasFDerivAt_apply (𝕜 := ℝ) 0 Z₀).log (by rw [hZ0]; exact hI.ne')
    have hlogIh := hIh.log hIhat0.ne'
    have h := (((((hIh.sub (hasFDerivAt_apply 0 Z₀)).add ((hlogI.sub hlogIh).const_mul P.η)).add
      (((hasFDerivAt_const P.βbar Z₀).sub (hasFDerivAt_apply 3 Z₀)).const_mul (P.υ ^ 2))).add
      (((((hasDerivAt_id (Z₀ 3)).div_const P.γ).comp_hasFDerivAt Z₀
        (hasFDerivAt_apply (𝕜 := ℝ) 3 Z₀)).mul ((hasFDerivAt_apply 1 Z₀).sub hRh)).mul
        ((hasFDerivAt_const (1 - P.η) Z₀).sub (hasFDerivAt_apply 1 Z₀))))).const_mul P.κ
    refine (h.congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp [reducedJac, jacPattern, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, hZ0, hZ1, hZ3, Parameters.Ibar]
    have hγ0 := hγ.ne'
    have hβ0 := hβbar.ne'
    have hβσ0 := hβσ.ne'
    simp only [Parameters.η]
    field_simp
    ring
  · -- `𝓑`
    have hφ := hasDerivAt_dotProduct_softmax P.β P.payoffBase hμ qbar
    have h := (hφ.comp_hasFDerivAt Z₀ (hasFDerivAt_apply (𝕜 := ℝ) 2 Z₀)).sub
      (hasFDerivAt_apply 3 Z₀)
    refine (h.congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp [reducedJac, jacPattern, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, slope, hZ2]
    ring

-- The threshold `υ₀²` on the weight `υ²` below which the Jacobian is Hurwitz.
noncomputable def weightThresholdSq (P : Parameters n) (μ qbar : ℝ) : ℝ :=
  let k := P.η * (P.βbar - P.σ)
  let m := P.σ * P.η * (P.βbar - P.σ) / P.βbar ^ 2
  let g₁ := P.κ * P.σ / (P.βbar - P.σ)
  let E₀ := P.κ * (P.σ ^ 2 / P.βbar ^ 2) * (P.η / (P.βbar - P.σ) + (1 - P.η) ^ 2 / P.γ)
  let f := slope P μ qbar
  (k * (P.ω + P.γ) + f * E₀ * (k + P.ω) - f * m * g₁) *
      ((k + P.ω) * (k * (P.ω + P.γ) + k + P.ω) + (k + P.ω) + f * E₀ + f * m * g₁) /
    ((1 + k + P.ω) ^ 2 * f * P.κ * k * (P.ω + P.γ))

theorem isHurwitz_reducedJac {P : Parameters n} {μ qbar : ℝ} (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : 0 < P.κ) (hσβ : P.σ < P.βbar) (hβbar : 0 < P.βbar) (hf : 0 < slope P μ qbar)
    (hυ : 0 < P.υ) (hυ₀ : P.υ ^ 2 < weightThresholdSq P μ qbar) :
    (reducedJac P μ qbar).IsHurwitz := by
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hη1 : P.η < 1 := by
    rw [Parameters.η, div_lt_one (by linarith)]; linarith
  have hβσ : 0 < P.βbar - P.σ := by linarith
  set k := P.η * (P.βbar - P.σ) with hk
  set m := P.σ * P.η * (P.βbar - P.σ) / P.βbar ^ 2 with hm
  set g₁ := P.κ * P.σ / (P.βbar - P.σ) with hg₁
  set g₂ := P.κ * P.σ * (1 - P.η) / P.γ with hg₂
  set E₀ := P.κ * (P.σ ^ 2 / P.βbar ^ 2) * (P.η / (P.βbar - P.σ) + (1 - P.η) ^ 2 / P.γ)
    with hE₀
  set f := slope P μ qbar with hfdef
  have hk0 : 0 < k := mul_pos hη0 hβσ
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  -- the two identities behind the coefficients
  have iden₁ : E₀ * k * (P.ω + P.γ) = m * (g₁ * P.ω + P.γ * g₂) := by
    simp only [E₀, k, m, g₁, g₂, Parameters.η]
    field_simp
    ring
  have iden₂ : E₀ * (k + P.ω) - m * g₁ = P.κ * (P.σ ^ 2 / P.βbar ^ 2) *
      (P.η * P.ω / (P.βbar - P.σ) + P.η * (P.βbar - P.σ) * (1 - P.η) ^ 2 / P.γ) := by
    simp only [E₀, k, m, g₁, Parameters.η]
    field_simp
    ring
  have hpos₂ : 0 ≤ E₀ * (k + P.ω) - m * g₁ := by
    rw [iden₂]; positivity
  set c₃₀ := k * (P.ω + P.γ) + f * E₀ * (k + P.ω) - f * m * g₁ with hc₃₀
  set D₀ := (k + P.ω) * (k * (P.ω + P.γ) + k + P.ω) + (k + P.ω) + f * E₀ + f * m * g₁
    with hD₀
  have hc₃₀ : 0 < c₃₀ := by
    have : 0 ≤ f * (E₀ * (k + P.ω) - m * g₁) := mul_nonneg hf.le hpos₂
    have e : c₃₀ = k * (P.ω + P.γ) + f * (E₀ * (k + P.ω) - m * g₁) := by simp only [c₃₀]; ring
    rw [e]; positivity
  have hm0 : 0 ≤ m * g₁ := by
    simp only [m, g₁]
    have : 0 ≤ P.σ ^ 2 := sq_nonneg _
    have e : P.σ * P.η * (P.βbar - P.σ) / P.βbar ^ 2 * (P.κ * P.σ / (P.βbar - P.σ)) =
        P.κ * P.η * P.σ ^ 2 / P.βbar ^ 2 := by field_simp
    rw [e]; positivity
  have hE₀0 : 0 ≤ E₀ := by
    simp only [E₀]
    have : 0 ≤ (1 - P.η) ^ 2 / P.γ := by positivity
    have : 0 ≤ P.η / (P.βbar - P.σ) := by positivity
    positivity
  have hD₀ : 0 < D₀ := by
    have : 0 ≤ f * E₀ := mul_nonneg hf.le hE₀0
    have : 0 ≤ f * m * g₁ := by rw [mul_assoc]; exact mul_nonneg hf.le hm0
    simp only [D₀]; positivity
  unfold reducedJac
  apply isHurwitz_jacPattern
  · positivity
  · have : 0 ≤ f * (P.κ * P.υ ^ 2) * (k + P.ω) := by positivity
    have e : k * (P.ω + P.γ) + f * (E₀ + P.κ * P.υ ^ 2) * (k + P.ω) - f * m * g₁ =
        c₃₀ + f * (P.κ * P.υ ^ 2) * (k + P.ω) := by simp only [c₃₀]; ring
    rw [e]; linarith
  · have e : f * (E₀ + P.κ * P.υ ^ 2) * k * (P.ω + P.γ) - f * m * (g₁ * P.ω + P.γ * g₂) =
        f * P.κ * P.υ ^ 2 * k * (P.ω + P.γ) := by
      have := iden₁
      linear_combination f * this
    rw [e]
    have : 0 < P.ω + P.γ := by linarith
    positivity
  · -- `Δ₃ = c₃ (c₁ c₂ - c₃) - c₁² c₄ ≥ c₃₀ D₀ - c₁² f κ k (ω + γ) υ² > 0`
    have hc₄ : f * (E₀ + P.κ * P.υ ^ 2) * k * (P.ω + P.γ) - f * m * (g₁ * P.ω + P.γ * g₂) =
        f * P.κ * P.υ ^ 2 * k * (P.ω + P.γ) := by
      have := iden₁
      linear_combination f * this
    rw [MathlibExt.Biology.Biophysics.HodgkinHuxleyCurrent.hurwitz3, hc₄]
    set c₃ := k * (P.ω + P.γ) + f * (E₀ + P.κ * P.υ ^ 2) * (k + P.ω) - f * m * g₁ with hc₃
    set c₁ := 1 + k + P.ω with hc₁
    set c₂ := k * (P.ω + P.γ) + k + P.ω + f * (E₀ + P.κ * P.υ ^ 2) with hc₂
    have e₁ : c₃ = c₃₀ + f * P.κ * P.υ ^ 2 * (k + P.ω) := by simp only [c₃, c₃₀]; ring
    have e₂ : c₁ * c₂ - c₃ = D₀ + f * P.κ * P.υ ^ 2 := by simp only [c₁, c₂, c₃, D₀]; ring
    have hle₁ : c₃₀ ≤ c₃ := by
      have : 0 ≤ f * P.κ * P.υ ^ 2 * (k + P.ω) := by positivity
      rw [e₁]; linarith
    have hle₂ : D₀ ≤ c₁ * c₂ - c₃ := by
      have : 0 ≤ f * P.κ * P.υ ^ 2 := by positivity
      rw [e₂]; linarith
    have hprod : c₃₀ * D₀ ≤ c₃ * (c₁ * c₂ - c₃) :=
      mul_le_mul hle₁ hle₂ hD₀.le (hc₃₀.le.trans hle₁)
    have hthr : c₁ ^ 2 * (f * P.κ * P.υ ^ 2 * k * (P.ω + P.γ)) < c₃₀ * D₀ := by
      have hden : 0 < c₁ ^ 2 * f * P.κ * k * (P.ω + P.γ) := by
        have : 0 < c₁ := by simp only [c₁]; positivity
        have : 0 < P.ω + P.γ := by linarith
        positivity
      have h1 : P.υ ^ 2 < c₃₀ * D₀ / (c₁ ^ 2 * f * P.κ * k * (P.ω + P.γ)) := hυ₀
      rw [lt_div_iff₀ hden] at h1
      linarith
    have e₃ : c₁ * c₂ * c₃ - c₃ ^ 2 - c₁ ^ 2 * (f * P.κ * P.υ ^ 2 * k * (P.ω + P.γ)) =
        c₃ * (c₁ * c₂ - c₃) - c₁ ^ 2 * (f * P.κ * P.υ ^ 2 * k * (P.ω + P.γ)) := by ring
    rw [e₃]
    linarith

-- The threshold is positive.
theorem weightThresholdSq_pos {P : Parameters n} {μ qbar : ℝ} (hγ : 0 < P.γ) (hω : 0 < P.ω)
    (hκ : 0 < P.κ) (hσβ : P.σ < P.βbar) (hβbar : 0 < P.βbar) (hf : 0 < slope P μ qbar) :
    0 < weightThresholdSq P μ qbar := by
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hη1 : P.η < 1 := by
    rw [Parameters.η, div_lt_one (by linarith)]; linarith
  have hβσ : 0 < P.βbar - P.σ := by linarith
  set k := P.η * (P.βbar - P.σ) with hk
  set m := P.σ * P.η * (P.βbar - P.σ) / P.βbar ^ 2 with hm
  set g₁ := P.κ * P.σ / (P.βbar - P.σ) with hg₁
  set E₀ := P.κ * (P.σ ^ 2 / P.βbar ^ 2) * (P.η / (P.βbar - P.σ) + (1 - P.η) ^ 2 / P.γ)
    with hE₀
  set f := slope P μ qbar with hfdef
  have hk0 : 0 < k := mul_pos hη0 hβσ
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  have iden₂ : E₀ * (k + P.ω) - m * g₁ = P.κ * (P.σ ^ 2 / P.βbar ^ 2) *
      (P.η * P.ω / (P.βbar - P.σ) + P.η * (P.βbar - P.σ) * (1 - P.η) ^ 2 / P.γ) := by
    simp only [E₀, k, m, g₁, Parameters.η]
    field_simp
    ring
  have hpos₂ : 0 ≤ E₀ * (k + P.ω) - m * g₁ := by
    rw [iden₂]; positivity
  have hm0 : 0 ≤ m * g₁ := by
    simp only [m, g₁]
    have e : P.σ * P.η * (P.βbar - P.σ) / P.βbar ^ 2 * (P.κ * P.σ / (P.βbar - P.σ)) =
        P.κ * P.η * P.σ ^ 2 / P.βbar ^ 2 := by field_simp
    rw [e]; positivity
  have hE₀0 : 0 ≤ E₀ := by
    simp only [E₀]
    have : 0 ≤ (1 - P.η) ^ 2 / P.γ := by positivity
    have : 0 ≤ P.η / (P.βbar - P.σ) := by positivity
    positivity
  have hc₃₀ : 0 < k * (P.ω + P.γ) + f * E₀ * (k + P.ω) - f * m * g₁ := by
    have : 0 ≤ f * (E₀ * (k + P.ω) - m * g₁) := mul_nonneg hf.le hpos₂
    have e : k * (P.ω + P.γ) + f * E₀ * (k + P.ω) - f * m * g₁ =
        k * (P.ω + P.γ) + f * (E₀ * (k + P.ω) - m * g₁) := by ring
    rw [e]; positivity
  have hD₀ : 0 < (k + P.ω) * (k * (P.ω + P.γ) + k + P.ω) + (k + P.ω) + f * E₀ + f * m * g₁ := by
    have : 0 ≤ f * E₀ := mul_nonneg hf.le hE₀0
    have : 0 ≤ f * m * g₁ := by rw [mul_assoc]; exact mul_nonneg hf.le hm0
    positivity
  have hden : 0 < (1 + k + P.ω) ^ 2 * f * P.κ * k * (P.ω + P.γ) := by
    have : 0 < P.ω + P.γ := by linarith
    have : 0 < 1 + k + P.ω := by positivity
    positivity
  exact div_pos (mul_pos hc₃₀ hD₀) hden

-- The slope `f` is positive when `β⃗` is not constant: it is a variance over `μ`.
theorem slope_pos {P : Parameters n} {μ qbar : ℝ} (hμ : 0 < μ) (hnc : ∃ i j, P.β i ≠ P.β j) :
    0 < slope P μ qbar := by
  set s := Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) with hsdef
  have hs : ∀ i, 0 < s i := Real.softmax_pos _
  have hs1 : ∑ i, s i = 1 := Real.sum_softmax _
  set mβ := ∑ i, P.β i * s i with hmβ
  have hvar : ∑ i, P.β i ^ 2 * s i - mβ ^ 2 = ∑ i, s i * (P.β i - mβ) ^ 2 := by
    have e : ∑ i, s i * (P.β i - mβ) ^ 2 =
        ∑ i, P.β i ^ 2 * s i - 2 * mβ * ∑ i, P.β i * s i + mβ ^ 2 * ∑ i, s i := by
      have h : ∀ i, s i * (P.β i - mβ) ^ 2 =
          P.β i ^ 2 * s i - 2 * mβ * (P.β i * s i) + mβ ^ 2 * s i := fun i => by ring
      simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e, hs1]; ring
  obtain ⟨i, j, hij⟩ := hnc
  obtain ⟨l, hl⟩ : ∃ l, P.β l ≠ mβ := by
    by_contra h
    push Not at h
    exact hij (by rw [h i, h j])
  have hl' : 0 < (P.β l - mβ) ^ 2 := by
    have := sub_ne_zero.2 hl
    positivity
  have hpos : 0 < ∑ i, s i * (P.β i - mβ) ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hs i).le (sq_nonneg _))
      ⟨l, Finset.mem_univ _, mul_pos (hs l) hl'⟩
  have e : slope P μ qbar = (∑ i, P.β i ^ 2 * s i - mβ ^ 2) / μ := rfl
  rw [e, hvar]
  exact div_pos hpos hμ

end Reduced

/-! ### Local exponential stability -/

-- A curve with right derivatives on `[0, ∞)` extended linearly to negative times has
-- two-sided derivatives on `[0, ∞)`.
theorem hasDerivAt_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X F : ℝ → E}
    (hX : ∀ t, 0 ≤ t → HasDerivWithinAt X (F t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => if 0 ≤ s then X s else X 0 + s • F 0) (F t) t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have h1 : HasDerivWithinAt (fun s => if 0 ≤ s then X s else X 0 + s • F 0) (F 0) (Ici 0) 0 :=
      (hX 0 le_rfl).congr (fun s hs => if_pos hs) (if_pos le_rfl)
    have hlin : HasDerivAt (fun s : ℝ => X 0 + s • F 0) (F 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F 0)).const_add (X 0)
    have h2 : HasDerivWithinAt (fun s => if 0 ≤ s then X s else X 0 + s • F 0) (F 0) (Iic 0) 0 := by
      refine hlin.hasDerivWithinAt.congr (fun s hs => ?_) (by simp)
      by_cases h : 0 ≤ s
      · have : s = 0 := le_antisymm hs h
        subst this; simp
      · simp [h]
    have := h2.union h1
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · refine ((hX t ht).hasDerivAt (Ici_mem_nhds hpos)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with s hs
    simp [hs.le]

section Local

variable {n : ℕ} [NeZero n]

-- The logit choice along the ramp `q ↦ q β⃗ + p₀` is Lipschitz near every point.
theorem exists_lipschitz_softmax (β p₀ : Fin n → ℝ) (μ q₀ : ℝ) :
    ∃ K ρ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ ∀ q, |q - q₀| < ρ →
      ‖Real.softmax (fun i => (q * β i + p₀ i) / μ) -
        Real.softmax (fun i => (q₀ * β i + p₀ i) / μ)‖ ≤ K * |q - q₀| := by
  have hc : ContDiff ℝ 1 fun q : ℝ => Real.softmax (fun i => (q * β i + p₀ i) / μ) := by
    refine contDiff_pi.2 fun i => ?_
    simp only [Real.softmax]
    refine (Real.contDiff_exp.comp (by fun_prop)).div
      (ContDiff.sum fun j _ => Real.contDiff_exp.comp (by fun_prop)) fun q => ?_
    exact (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  obtain ⟨K, U, hU, hK⟩ := hc.contDiffAt.exists_lipschitzOnWith (x := q₀)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨K, ρ, K.2, hρ, fun q hq => ?_⟩
  have h1 : q ∈ U := hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have h2 : q₀ ∈ U := hball (Metric.mem_ball_self hρ)
  have := hK.dist_le_mul q h1 q₀ h2
  rwa [dist_eq_norm, Real.dist_eq] at this

-- The distance of a state of the closed loop from the equilibrium `(Ī, R̄, q̄, x̄)`, with
-- `x̄ = softmax ((q̄ β⃗ + p₀) / μ)` (sup norm on `x`).
noncomputable def eqDist (P : Parameters n) (μ qbar : ℝ) (I R q : ℝ → ℝ) (x : ℝ → Fin n → ℝ)
    (t : ℝ) : ℝ :=
  max (max |I t - P.Ibar| |R t - (1 - P.η) * (1 - P.σ / P.βbar)|)
    (max |q t - qbar| ‖x t - Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ)‖)

-- Local exponential stability of the closed loop with the logit rule, for small `υ`.
set_option maxHeartbeats 1000000 in
theorem locallyExpStable {P : Parameters n} {μ qbar : ℝ} (hμ : 0 < μ) (hβ : ∀ i, 0 < P.β i)
    (hγ : 0 < P.γ) (hω : 0 < P.ω) (hκ : 0 < P.κ) (hσβ : P.σ < P.βbar)
    (hnc : ∃ i j, P.β i ≠ P.β j)
    (hqbar : P.β ⬝ᵥ Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) = P.βbar)
    (hυ : 0 < P.υ) (hυ₀ : P.υ ^ 2 < weightThresholdSq P μ qbar) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ I R q : ℝ → ℝ, ∀ x : ℝ → Fin n → ℝ,
      IsSolution P (entropyPerturbation μ) I R q x → eqDist P μ qbar I R q x 0 < δ →
        ∀ t, 0 ≤ t → eqDist P μ qbar I R q x t ≤
          C * Real.exp (-(α * t)) * eqDist P μ qbar I R q x 0 := by
  set p₀ := P.payoffBase with hp₀
  set g : ℝ → Fin n → ℝ := fun q' => Real.softmax (fun i => (q' * P.β i + p₀ i) / μ) with hg
  set xbar := g qbar with hxbar
  set Zbar := reducedEq P qbar with hZbar
  have hβbar : 0 < P.βbar := by
    rw [← hqbar]
    exact Finset.sum_pos (fun i _ => mul_pos (hβ i) (Real.softmax_pos _ i)) Finset.univ_nonempty
  have hη0 : 0 < P.η := div_pos hω (by linarith)
  have hβσ : 0 < P.βbar - P.σ := by linarith
  have hωγ : P.ω + P.γ ≠ 0 := by linarith
  -- the equilibrium is a rest point of the reduced field
  have hf0 : reducedField P μ Zbar = 0 := by
    ext i
    fin_cases i
    · have e : reducedField P μ Zbar 0 = (P.βbar * (1 - P.Ibar - (1 - P.η) *
          (1 - P.σ / P.βbar)) - P.σ) * P.Ibar := rfl
      have h : P.βbar * (1 - P.Ibar - (1 - P.η) * (1 - P.σ / P.βbar)) - P.σ = 0 := by
        simp only [Parameters.Ibar, Parameters.η]; field_simp; ring
      show reducedField P μ Zbar 0 = 0
      rw [e, h, zero_mul]
    · have e : reducedField P μ Zbar 1 = P.γ * P.Ibar - P.ω * ((1 - P.η) *
          (1 - P.σ / P.βbar)) := rfl
      show reducedField P μ Zbar 1 = 0
      rw [e]
      simp only [Parameters.Ibar, Parameters.η]
      field_simp
      ring
    · simp only [reducedField, Zbar, reducedEq, Parameters.plannerRate, Parameters.Ihat,
        Parameters.Rhat, Parameters.Ibar]
      simp
    · show P.β ⬝ᵥ Real.softmax (fun i => (qbar * P.β i + P.payoffBase i) / μ) - P.βbar = 0
      rw [sub_eq_zero]
      exact hqbar
  have hfA := hasFDerivAt_reducedField (qbar := qbar) hμ.ne' hγ hω hσβ hβbar
  have hA := isHurwitz_reducedJac hγ hω hκ hσβ hβbar (slope_pos hμ hnc) hυ hυ₀
  obtain ⟨δ₀, C₀, α₀, hδ₀, hC₀, hα₀, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hf0 hfA hA
  obtain ⟨K, ρ, hK, hρ, hKl⟩ := exists_lipschitz_softmax P.β p₀ μ qbar
  set Lβ := ∑ i, |P.β i| with hLβ
  have hLβ0 : 0 ≤ Lβ := Finset.sum_nonneg fun i _ => abs_nonneg _
  set α := min α₀ (1 / 2) with hα
  have hα0 : 0 < α := lt_min hα₀ (by norm_num)
  have hαle : α ≤ α₀ := min_le_left _ _
  have hαhalf : α ≤ 1 / 2 := min_le_right _ _
  set c₀ := C₀ * (1 + Lβ) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set δ := min (δ₀ / (1 + Lβ)) (ρ / c₀) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, max c₀ (1 + 2 * K * c₀), α, hδ0, lt_max_of_lt_left hc₀0, hα0, ?_⟩
  intro I R q x hsol hd0 t ht
  set d0 := eqDist P μ qbar I R q x 0 with hd0def
  have hd00 : 0 ≤ d0 := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  -- the population equation with the logit choice
  have hxd : ∀ s, 0 ≤ s → HasDerivWithinAt x (g (q s) - x s) (Ici 0) s := by
    intro s hs
    have := hsol.population s hs
    rw [choice_payoff (isAdmissiblePerturbation_entropy hμ), choice_entropy hμ] at this
    convert this using 2
  -- the reduced curve
  set Z : ℝ → Fin 4 → ℝ := fun s => ![I s, R s, q s, P.β ⬝ᵥ x s] with hZ
  have hZd : ∀ s, 0 ≤ s → HasDerivWithinAt Z (reducedField P μ (Z s)) (Ici 0) s := by
    intro s hs
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [Z, reducedField] using hsol.infected s hs
    · simpa [Z, reducedField] using hsol.recovered s hs
    · simpa [Z, reducedField] using hsol.planner s hs
    · have h1 := hasDerivWithinAt_dotProduct P.β (hxd s hs)
      have e : reducedField P μ (Z s) 3 = P.β ⬝ᵥ (g (q s) - x s) := by
        show P.β ⬝ᵥ Real.softmax (fun i => (q s * P.β i + P.payoffBase i) / μ) -
          P.β ⬝ᵥ x s = _
        rw [dotProduct_sub]
      exact h1.congr_deriv e.symm
  set Zt : ℝ → Fin 4 → ℝ := fun s => if 0 ≤ s then Z s else Z 0 + s • reducedField P μ (Z 0)
    with hZt
  have hZtd : ∀ s, 0 ≤ s → HasDerivAt Zt (reducedField P μ (Zt s)) s := by
    intro s hs
    have := hasDerivAt_extend hZd hs
    simpa [Zt, hs] using this
  have hZt0 : Zt 0 = Z 0 := by simp [Zt]
  -- the reduced initial distance
  have hβx : ∀ s, P.β ⬝ᵥ x s - P.βbar = P.β ⬝ᵥ (x s - xbar) := by
    intro s
    rw [dotProduct_sub, ← hqbar]
  have hdotle : ∀ v : Fin n → ℝ, |P.β ⬝ᵥ v| ≤ Lβ * ‖v‖ := by
    intro v
    calc |P.β ⬝ᵥ v| ≤ ∑ i, |P.β i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |P.β i| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i)
          (abs_nonneg _)
      _ = Lβ * ‖v‖ := by rw [← Finset.sum_mul]
  have hZ0le : ‖Zt 0 - Zbar‖ ≤ (1 + Lβ) * d0 := by
    rw [hZt0, pi_norm_le_iff_of_nonneg (by positivity)]
    have hI0 : |I 0 - P.Ibar| ≤ d0 := (le_max_left _ _).trans (le_max_left _ _)
    have hR0 : |R 0 - (1 - P.η) * (1 - P.σ / P.βbar)| ≤ d0 :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hq0 : |q 0 - qbar| ≤ d0 := (le_max_left _ _).trans (le_max_right _ _)
    have hx0 : ‖x 0 - xbar‖ ≤ d0 := (le_max_right _ _).trans (le_max_right _ _)
    have hd1 : d0 ≤ (1 + Lβ) * d0 := by nlinarith
    intro i
    fin_cases i
    · simpa [Z, Zbar, reducedEq] using hI0.trans hd1
    · simpa [Z, Zbar, reducedEq] using hR0.trans hd1
    · simpa [Z, Zbar, reducedEq] using hq0.trans hd1
    · rw [Pi.sub_apply, Real.norm_eq_abs]
      show |P.β ⬝ᵥ x 0 - P.βbar| ≤ (1 + Lβ) * d0
      rw [hβx]
      calc |P.β ⬝ᵥ (x 0 - xbar)| ≤ Lβ * ‖x 0 - xbar‖ := hdotle _
        _ ≤ Lβ * d0 := by gcongr
        _ ≤ (1 + Lβ) * d0 := by nlinarith
  have hZsmall : ‖Zt 0 - Zbar‖ < δ₀ := by
    calc ‖Zt 0 - Zbar‖ ≤ (1 + Lβ) * d0 := hZ0le
      _ < (1 + Lβ) * (δ₀ / (1 + Lβ)) := by
          gcongr; exact hd0.trans_le (min_le_left _ _)
      _ = δ₀ := by field_simp
  have hZdec := hdecay Zt hZtd hZsmall
  -- the reduced coordinates decay
  have hZs : ∀ s, 0 ≤ s → ‖Z s - Zbar‖ ≤ c₀ * Real.exp (-(α₀ * s)) * d0 := by
    intro s hs
    have h1 := hZdec s hs
    have hZts : Zt s = Z s := by simp [Zt, hs]
    rw [hZts] at h1
    calc ‖Z s - Zbar‖ ≤ C₀ * Real.exp (-(α₀ * s)) * ‖Zt 0 - Zbar‖ := h1
      _ ≤ C₀ * Real.exp (-(α₀ * s)) * ((1 + Lβ) * d0) := by gcongr
      _ = c₀ * Real.exp (-(α₀ * s)) * d0 := by rw [hc₀]; ring
  have hcomp : ∀ s, 0 ≤ s → ∀ j : Fin 4, |Z s j - Zbar j| ≤ c₀ * Real.exp (-(α₀ * s)) * d0 := by
    intro s hs j
    calc |Z s j - Zbar j| = ‖(Z s - Zbar) j‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖Z s - Zbar‖ := norm_le_pi_norm _ j
      _ ≤ _ := hZs s hs
  have hexp : ∀ s, 0 ≤ s → Real.exp (-(α₀ * s)) ≤ Real.exp (-(α * s)) := by
    intro s hs
    exact Real.exp_le_exp.2 (by nlinarith)
  -- `q` stays in the Lipschitz neighbourhood
  have hqρ : ∀ s, 0 ≤ s → |q s - qbar| < ρ := by
    intro s hs
    have h1 := hcomp s hs 2
    simp only [Z, Zbar, reducedEq] at h1
    simp only [Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val_zero] at h1
    have h2 : Real.exp (-(α₀ * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : d0 < ρ / c₀ := hd0.trans_le (min_le_right _ _)
    calc |q s - qbar| ≤ c₀ * Real.exp (-(α₀ * s)) * d0 := h1
      _ ≤ c₀ * 1 * d0 := by gcongr
      _ < c₀ * 1 * (ρ / c₀) := by gcongr
      _ = ρ := by field_simp
  -- the population state decays coordinatewise
  set xt : ℝ → Fin n → ℝ := fun s => if 0 ≤ s then x s else x 0 + s • (g (q 0) - x 0) with hxt
  have hxtd : ∀ s, 0 ≤ s → HasDerivAt xt (g (q s) - x s) s := fun s hs => hasDerivAt_extend hxd hs
  have hxbound : ∀ i, |x t i - xbar i| ≤ (1 + 2 * K * c₀) * Real.exp (-(α * t)) * d0 := by
    intro i
    set w : ℝ → ℝ := fun s => Real.exp (α * s) * (xt s i - xbar i) with hw
    set G := K * c₀ * d0 with hG
    have hwd : ∀ s, 0 ≤ s → HasDerivAt w (-(1 - α) * w s +
        Real.exp (α * s) * (g (q s) i - xbar i)) s := by
      intro s hs
      have h1 := (hasDerivAt_pi.1 (hxtd s hs)) i
      have h2 : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * s) * α) s := by
        simpa using ((hasDerivAt_id s).const_mul α).exp
      have h3 := h2.mul (h1.sub_const (xbar i))
      refine h3.congr_deriv ?_
      have hxts : xt s = x s := by simp [xt, hs]
      simp only [w, hxts, Pi.sub_apply]
      ring
    have hgb : ∀ s, 0 ≤ s → |Real.exp (α * s) * (g (q s) i - xbar i)| ≤ G := by
      intro s hs
      have h1 : |g (q s) i - xbar i| ≤ K * |q s - qbar| := by
        calc |g (q s) i - xbar i| = ‖(g (q s) - g qbar) i‖ := by
              rw [Pi.sub_apply, Real.norm_eq_abs]
          _ ≤ ‖g (q s) - g qbar‖ := norm_le_pi_norm _ i
          _ ≤ K * |q s - qbar| := hKl (q s) (hqρ s hs)
      have h2 := hcomp s hs 2
      simp only [Z, Zbar, reducedEq] at h2
      simp only [Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val_zero] at h2
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (α * s) * |g (q s) i - xbar i|
          ≤ Real.exp (α * s) * (K * (c₀ * Real.exp (-(α₀ * s)) * d0)) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hK)
        _ = K * c₀ * d0 * (Real.exp (α * s) * Real.exp (-(α₀ * s))) := by ring
        _ ≤ K * c₀ * d0 * 1 := by
            gcongr
            rw [← Real.exp_add]
            exact Real.exp_le_one_iff.2 (by nlinarith)
        _ = G := by rw [hG]; ring
    have hlam : (0 : ℝ) < 1 / 2 := by norm_num
    have hdec := MathlibExt.Analysis.ODE.ComparisonBounds.abs_le_of_decay hlam hwd
      (fun s _ => by linarith) hgb ht
    have hw0 : |w 0| ≤ d0 := by
      simp only [w, xt, le_refl, if_true, mul_zero, Real.exp_zero, one_mul]
      calc |x 0 i - xbar i| = ‖(x 0 - xbar) i‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖x 0 - xbar‖ := norm_le_pi_norm _ i
        _ ≤ d0 := (le_max_right _ _).trans (le_max_right _ _)
    have hwt : w t = Real.exp (α * t) * (x t i - xbar i) := by simp [w, xt, ht]
    have hG0 : 0 ≤ G := by positivity
    have h1 : |w t| ≤ d0 + 2 * G := by
      have : Real.exp (-(1 / 2) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc |w t| ≤ |w 0| * Real.exp (-(1 / 2) * t) + G / (1 / 2) := hdec
        _ ≤ d0 * 1 + G / (1 / 2) := by gcongr
        _ = d0 + 2 * G := by ring
    rw [hwt, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
    have h2 : |x t i - xbar i| ≤ Real.exp (-(α * t)) * (d0 + 2 * G) := by
      rw [← le_div_iff₀' (Real.exp_pos _)] at h1
      calc |x t i - xbar i| ≤ (d0 + 2 * G) / Real.exp (α * t) := h1
        _ = Real.exp (-(α * t)) * (d0 + 2 * G) := by rw [Real.exp_neg]; field_simp
    calc |x t i - xbar i| ≤ Real.exp (-(α * t)) * (d0 + 2 * G) := h2
      _ = (1 + 2 * K * c₀) * Real.exp (-(α * t)) * d0 := by rw [hG]; ring
  -- assemble
  have hC1 : c₀ ≤ max c₀ (1 + 2 * K * c₀) := le_max_left _ _
  have hC2 : 1 + 2 * K * c₀ ≤ max c₀ (1 + 2 * K * c₀) := le_max_right _ _
  have hE := Real.exp_pos (-(α * t))
  have hfin : ∀ j : Fin 4, j ≠ 3 → |Z t j - Zbar j| ≤
      max c₀ (1 + 2 * K * c₀) * Real.exp (-(α * t)) * d0 := by
    intro j _
    calc |Z t j - Zbar j| ≤ c₀ * Real.exp (-(α₀ * t)) * d0 := hcomp t ht j
      _ ≤ max c₀ (1 + 2 * K * c₀) * Real.exp (-(α * t)) * d0 := by
          gcongr
  have hxfin : ‖x t - xbar‖ ≤ max c₀ (1 + 2 * K * c₀) * Real.exp (-(α * t)) * d0 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    calc |x t i - xbar i| ≤ (1 + 2 * K * c₀) * Real.exp (-(α * t)) * d0 := hxbound i
      _ ≤ _ := by gcongr
  have hIfin := hfin 0 (by decide)
  have hRfin := hfin 1 (by decide)
  have hqfin := hfin 2 (by decide)
  simp only [Z, Zbar, reducedEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ] at hIfin hRfin hqfin
  exact max_le (max_le hIfin hRfin) (max_le hqfin hxfin)

end Local

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
