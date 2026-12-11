/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Norm-preserving extensions from a subspace of `L¹` need not be unique

Take counting measure on the two-point space, so that $L^1$ is the plane with the norm
$|a|+|b|$. On the line $Y$ of functions vanishing at the second point, the functional
$f\mapsto f(0)$ has norm one. For every $|c|\le1$ the functional $f\mapsto f(0)+cf(1)$ extends
it with norm one; $c=0$ and $c=1$ give two distinct extensions.
-/

public section

open MeasureTheory

namespace NonuniqueHahnBanach

local notation "μ" => (Measure.count : Measure (Fin 2))

local notation "V" => Lp ℝ 1 (Measure.count : Measure (Fin 2))

private theorem add_apply (f g : V) (x : Fin 2) : (f + g) x = f x + g x :=
  Measure.ae_count_iff.mp (Lp.coeFn_add f g) x

private theorem smul_apply (t : ℝ) (f : V) (x : Fin 2) : (t • f) x = t * f x :=
  Measure.ae_count_iff.mp (Lp.coeFn_smul t f) x

private theorem norm_eq (f : V) : ‖f‖ = |f 0| + |f 1| := by
  rw [L1.norm_eq_integral_norm, integral_fintype (L1.integrable_coeFn f).norm]
  simp [Fin.sum_univ_two, measureReal_def]

/-- The functional `f ↦ f 0 + c * f 1` on `L¹`. -/
private noncomputable def lin (c : ℝ) : V →ₗ[ℝ] ℝ where
  toFun f := f 0 + c * f 1
  map_add' f g := by rw [add_apply, add_apply]; ring
  map_smul' t f := by rw [smul_apply, smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem abs_lin_le {c : ℝ} (hc : |c| ≤ 1) (f : V) : ‖lin c f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, norm_eq, Real.norm_eq_abs]
  change |f 0 + c * f 1| ≤ _
  calc |f 0 + c * f 1| ≤ |f 0| + |c| * |f 1| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |f 0| + 1 * |f 1| := by gcongr
    _ = _ := by ring

/-- The bounded functional `f ↦ f 0 + c * f 1`, for `|c| ≤ 1`. -/
private noncomputable def ext (c : ℝ) (hc : |c| ≤ 1) : V →L[ℝ] ℝ :=
  (lin c).mkContinuous 1 (abs_lin_le hc)

private theorem ext_apply (c : ℝ) (hc : |c| ≤ 1) (f : V) : ext c hc f = f 0 + c * f 1 := rfl

private theorem count_ne_top (i : Fin 2) : μ {i} ≠ ⊤ := by simp

/-- The indicator of the point `i`. -/
private noncomputable def delta (i : Fin 2) : V :=
  indicatorConstLp 1 (measurableSet_singleton i) (count_ne_top i) (1 : ℝ)

private theorem delta_apply (i x : Fin 2) : delta i x = if x = i then 1 else 0 := by
  have h : ⇑(delta i) =ᵐ[(Measure.count : Measure (Fin 2))] _ := indicatorConstLp_coeFn
  have := Measure.ae_count_iff.mp h x
  rw [this]
  by_cases hx : x = i <;> simp [hx]

private theorem norm_delta (i : Fin 2) : ‖delta i‖ = 1 := by
  rw [norm_eq, delta_apply, delta_apply]
  fin_cases i <;> simp

private theorem norm_ext (c : ℝ) (hc : |c| ≤ 1) : ‖ext c hc‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have := (ext c hc).le_opNorm (delta 0)
  rw [ext_apply, delta_apply, delta_apply, norm_delta, mul_one] at this
  simpa using this

/-- **A norm-one functional on a subspace of $L^1$ with two norm-one extensions.** For counting
measure on the two-point space `Fin 2` there are a subspace $Y$ of $L^1$, a bounded linear
functional $f$ on $Y$ of norm one, and two distinct bounded linear functionals on $L^1$ that
extend $f$ and both have norm one.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.1, p. 192, https://bass.math.uconn.edu/. The example is derived here. -/
theorem exists_two_norm_one_extensions :
    ∃ (Y : Submodule ℝ (Lp ℝ 1 (Measure.count : Measure (Fin 2)))) (f : Y →L[ℝ] ℝ)
      (F₁ F₂ : Lp ℝ 1 (Measure.count : Measure (Fin 2)) →L[ℝ] ℝ),
      ‖f‖ = 1 ∧ F₁ ≠ F₂ ∧ (∀ y : Y, F₁ y = f y) ∧ (∀ y : Y, F₂ y = f y) ∧
        ‖F₁‖ = 1 ∧ ‖F₂‖ = 1 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  set Y : Submodule ℝ V := Submodule.span ℝ {delta 0}
  -- on `Y` the second coordinate vanishes
  have hY : ∀ y : Y, (y : V) 1 = 0 := fun y ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp y.2
    rw [← ht, smul_apply, delta_apply]; simp
  refine ⟨Y, (ext 0 h0).comp Y.subtypeL, ext 0 h0, ext 1 h1, ?_, ?_, fun _ ↦ rfl, fun y ↦ ?_,
    norm_ext 0 h0, norm_ext 1 h1⟩
  · refine le_antisymm ?_ ?_
    · calc ‖(ext 0 h0).comp Y.subtypeL‖ ≤ ‖ext 0 h0‖ * ‖Y.subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := by
          gcongr
          · exact (norm_ext 0 h0).le
          · exact Submodule.norm_subtypeL_le Y
        _ = 1 := one_mul 1
    · have hmem : delta 0 ∈ Y := Submodule.mem_span_singleton_self _
      have := ((ext 0 h0).comp Y.subtypeL).le_opNorm ⟨delta 0, hmem⟩
      rw [show ‖(⟨delta 0, hmem⟩ : Y)‖ = 1 from norm_delta 0, mul_one] at this
      refine this.trans_eq' ?_
      simp [ext_apply, delta_apply]
  · intro h
    have := congrArg (fun F : V →L[ℝ] ℝ ↦ F (delta 1)) h
    simp [ext_apply, delta_apply] at this
  · simp [ext_apply, hY y]

end NonuniqueHahnBanach
