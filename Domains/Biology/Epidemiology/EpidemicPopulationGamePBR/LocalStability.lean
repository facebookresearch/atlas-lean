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

end Reduced

end Domains.Biology.Epidemiology.EpidemicPopulationGamePBR
