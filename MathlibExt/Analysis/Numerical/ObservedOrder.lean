/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Three-grid observed order of accuracy

For fine-to-coarse values on three grids with a common refinement ratio, the observed
order compares the two successive differences. An order is returned only when the
refinement ratio exceeds one and the successive differences have the same nonzero
sign. A positive order means decreasing difference magnitudes toward the fine grid,
not convergence as the spacing tends to zero. Indeed, for every proposed limit there
is a function through the three samples with that limit.

## References

* W. L. Oberkampf and T. G. Trucano, *Verification and Validation in Computational
  Fluid Dynamics*, Sandia Report SAND2002-0529 (March 2002), §3.3.3, equation (11),
  for the three-grid logarithmic formula with a common refinement ratio.
  <https://www.osti.gov/servlets/purl/793406>
-/

public section

open Filter Set Topology

namespace MathlibExt.Analysis.Numerical

/-- **Ratio of successive grid differences.** For values from fine to coarse, the
ratio is $(f_3-f_2)/(f_2-f_1)$. When $f_2=f_1$ this auxiliary ratio is totalized to
zero; `observedOrder` rejects that input. -/
noncomputable def threeGridRatio (f₁ f₂ f₃ : ℝ) : ℝ := (f₃ - f₂) / (f₂ - f₁)

/-- The successive-difference ratio equals the coarse-pair difference divided by
 the fine-pair difference. -/
theorem threeGridRatio_eq (f₁ f₂ f₃ : ℝ) :
    threeGridRatio f₁ f₂ f₃ = (f₃ - f₂) / (f₂ - f₁) := by
  simp only [threeGridRatio]

/-- **Three-grid observed order of accuracy.** Let `r` be the common refinement
ratio from fine to medium and from medium to coarse, and let `f₁`, `f₂`, `f₃` be
 the corresponding values. Return $\log(\rho)/\log(r)$ for $r>1$, $f_2 \ne f_1$ and
$\rho=(f_3-f_2)/(f_2-f_1)>0$, and no order otherwise. -/
noncomputable def observedOrder (r f₁ f₂ f₃ : ℝ) : Option ℝ :=
  if 1 < r ∧ f₂ ≠ f₁ ∧ 0 < threeGridRatio f₁ f₂ f₃ then
    some (Real.log (threeGridRatio f₁ f₂ f₃) / Real.log r)
  else none

/-- An observed order equals `p` exactly when the refinement ratio exceeds one,
 the fine-pair difference is nonzero, the ratio of successive differences is
positive, and `p` is the quotient of the corresponding logarithms. -/
theorem observedOrder_eq_some_iff {r f₁ f₂ f₃ p : ℝ} :
    observedOrder r f₁ f₂ f₃ = some p ↔
      (1 < r ∧ f₂ ≠ f₁ ∧ 0 < threeGridRatio f₁ f₂ f₃) ∧
        p = Real.log (threeGridRatio f₁ f₂ f₃) / Real.log r := by
  by_cases h : 1 < r ∧ f₂ ≠ f₁ ∧ 0 < threeGridRatio f₁ f₂ f₃
  · rw [observedOrder, ite_eq_left h, Option.some.injEq]
    exact ⟨fun e ↦ ⟨h, e.symm⟩, fun e ↦ e.2.symm⟩
  · simp [observedOrder, h]

/-- The observed order is undefined exactly when its refinement or sign condition fails. -/
theorem observedOrder_eq_none_iff {r f₁ f₂ f₃ : ℝ} :
    observedOrder r f₁ f₂ f₃ = none ↔
      ¬ (1 < r ∧ f₂ ≠ f₁ ∧ 0 < threeGridRatio f₁ f₂ f₃) := by
  by_cases h : 1 < r ∧ f₂ ≠ f₁ ∧ 0 < threeGridRatio f₁ f₂ f₃ <;>
    simp [observedOrder, h]

/-- **Sign of the observed order.** If the observed order exists, it is positive,
zero, or negative according as the successive-difference ratio is above, equal
to, or below one. -/
theorem observedOrder_sign {r f₁ f₂ f₃ p : ℝ} (h : observedOrder r f₁ f₂ f₃ = some p) :
    (0 < p ↔ 1 < threeGridRatio f₁ f₂ f₃) ∧
      (p = 0 ↔ threeGridRatio f₁ f₂ f₃ = 1) ∧ (p < 0 ↔ threeGridRatio f₁ f₂ f₃ < 1) := by
  obtain ⟨⟨hr, _, hρ⟩, rfl⟩ := observedOrder_eq_some_iff.mp h
  have hl := Real.log_pos hr
  refine ⟨(div_pos_iff_of_pos_right hl).trans (Real.log_pos_iff hρ.le), ?_, ?_⟩
  · constructor
    · intro h
      have hn := (div_eq_zero_iff.mp h).resolve_right hl.ne'
      rcases Real.log_eq_zero.mp hn with e | e | e
      · exact (hρ.ne' e).elim
      · exact e
      · rw [e] at hρ
        norm_num at hρ
    · intro e
      simp [e]
  · rw [div_lt_iff₀ hl, zero_mul]
    exact Real.log_neg_iff hρ

/-- **Positive observed order and shrinking sample differences.** At a defined order,
positivity is equivalent to the fine-pair difference being smaller in magnitude than
 the coarse-pair difference. This compares only the sampled values. -/
theorem observedOrder_pos_iff_abs {r f₁ f₂ f₃ p : ℝ}
    (h : observedOrder r f₁ f₂ f₃ = some p) : 0 < p ↔ |f₂ - f₁| < |f₃ - f₂| := by
  have ⟨⟨_, h21, hρ⟩, _⟩ := observedOrder_eq_some_iff.mp h
  have h21' : 0 < |f₂ - f₁| := abs_pos.mpr (sub_ne_zero.mpr h21)
  have e : threeGridRatio f₁ f₂ f₃ = |f₃ - f₂| / |f₂ - f₁| := by
    calc
      threeGridRatio f₁ f₂ f₃ = |threeGridRatio f₁ f₂ f₃| := (abs_of_pos hρ).symm
      _ = |f₃ - f₂| / |f₂ - f₁| := by rw [threeGridRatio_eq, abs_div]
  rw [(observedOrder_sign h).1, e, lt_div_iff₀ h21', one_mul]

/-- **Three samples do not identify a limit.** For any three distinct positive spacings
and any three specified values, every real number occurs as the limit at zero from
above of a function matching those samples. -/
theorem exists_tendsto_of_three_samples {h₁ h₂ h₃ : ℝ} (h₁pos : 0 < h₁)
    (h₁₂ : h₁ < h₂) (h₂₃ : h₂ < h₃) (f₁ f₂ f₃ L : ℝ) :
    ∃ F : ℝ → ℝ, F h₁ = f₁ ∧ F h₂ = f₂ ∧ F h₃ = f₃ ∧
      Tendsto F (nhdsWithin 0 (Ioi 0)) (𝓝 L) := by
  let F : ℝ → ℝ := fun h ↦ if h = h₁ then f₁ else if h = h₂ then f₂ else if h = h₃ then f₃ else L
  refine ⟨F, by simp [F], by simp [F, ne_of_gt h₁₂],
    by simp [F, ne_of_gt (h₁₂.trans h₂₃), ne_of_gt h₂₃], ?_⟩
  have he : (fun _ : ℝ ↦ L) =ᶠ[𝓝 (0 : ℝ)] F := by
    filter_upwards [Iio_mem_nhds h₁pos] with u hu
    change u < h₁ at hu
    simp [F, hu.ne, (hu.trans h₁₂).ne, ((hu.trans h₁₂).trans h₂₃).ne]
  have hc : Tendsto (fun _ : ℝ ↦ L) (𝓝 (0 : ℝ)) (𝓝 L) := tendsto_const_nhds
  exact (hc.congr' he).mono_left nhdsWithin_le_nhds

end MathlibExt.Analysis.Numerical
