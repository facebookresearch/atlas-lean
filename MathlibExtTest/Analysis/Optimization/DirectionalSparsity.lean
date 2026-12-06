/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Optimization.DirectionalSparsity

/-!
# Tests for directional sparsity in time

One time and one space point carrying Dirac masses reduce the variational inequality to the
scalar problem of minimizing `d u + u² / 2 + κ |u|` over `[-1, 1]`. Two witnesses satisfy every
hypothesis of `ae_sliceNorm_eq_zero_iff`: an active one (`d = -3`, `u = 1`, `λ = 1`, so
`‖u‖ = 1 ≠ 0` and `‖d‖ = 3 > κ = 1`) and an inactive one (`d = -1/2`, `u = 0`, `λ = 1/2`, so
`‖d‖ = 1/2 ≤ κ`).
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Optimization.DirectionalSparsity

open MeasureTheory Set
open MathlibExt.Analysis.Optimization.DirectionalSparsity

private theorem integral_unit (f : Unit × Unit → ℝ) :
    ∫ z, f z ∂((Measure.dirac ()).prod (Measure.dirac ())) = f ((), ()) := by
  rw [Measure.dirac_prod_dirac, integral_dirac]

private theorem sliceNorm_unit (f : Unit × Unit → ℝ) (t : Unit) :
    sliceNorm (Measure.dirac ()) f t = |f (t, ())| := by
  rw [sliceNorm, integral_dirac, Real.sqrt_sq_eq_abs]

private theorem timeL1L2Norm_unit (f : Unit × Unit → ℝ) :
    timeL1L2Norm (Measure.dirac ()) (Measure.dirac ()) f = |f ((), ())| := by
  rw [timeL1L2Norm, integral_dirac, sliceNorm_unit]

private theorem le_one_of_ae {v : Unit × Unit → ℝ}
    (hv : ∀ᵐ z ∂((Measure.dirac ()).prod (Measure.dirac ())), v z ∈ Icc (-1 : ℝ) 1) :
    v ((), ()) ∈ Icc (-1 : ℝ) 1 := by
  rw [Measure.dirac_prod_dirac, ae_dirac_eq] at hv
  exact Filter.eventually_pure.1 hv

/-- Active witness: `u = 1` with `λ = 1 = u / ‖u‖` is a subgradient of `g_T`. -/
theorem active_subgradient : IsTimeL1L2Subgradient (Measure.dirac ()) (Measure.dirac ())
    (fun _ => 1) (fun _ => 1) := by
  refine ⟨memLp_const 1, fun v _ => ?_⟩
  rw [timeL1L2Norm_unit, timeL1L2Norm_unit, integral_unit]
  simp only [abs_one, one_mul]
  linarith [le_abs_self (v ((), ()))]

/-- Active witness: `u = 1` solves the variational inequality for `d = -3`, `κ = b₀ = 1` on the
box `[-1, 1]`. -/
theorem active_vi : ∀ v : Unit × Unit → ℝ,
    AEStronglyMeasurable v ((Measure.dirac ()).prod (Measure.dirac ())) →
    (∀ᵐ z ∂((Measure.dirac ()).prod (Measure.dirac ())), v z ∈ Icc (-1 : ℝ) 1) →
    0 ≤ ∫ z, ((fun _ => (-3 : ℝ)) z + 1 * (fun _ => (1 : ℝ)) z + 1 * (fun _ => (1 : ℝ)) z) *
      (v z - (fun _ => (1 : ℝ)) z) ∂((Measure.dirac ()).prod (Measure.dirac ())) := by
  intro v _ hv
  rw [integral_unit]
  have := (le_one_of_ae hv).2
  nlinarith

/-- The active witness is nondegenerate: `‖u‖ = 1` and `‖d‖ = 3 > κ = 1`. -/
theorem active_values : sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (1 : ℝ)) () = 1 ∧
    1 < sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (-3 : ℝ)) () := by
  rw [sliceNorm_unit, sliceNorm_unit]
  norm_num

/-- The sparsity equivalence at the active witness. -/
example : ∀ᵐ t ∂(Measure.dirac ()),
    sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (1 : ℝ)) t = 0 ↔
      sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (-3 : ℝ)) t ≤ 1 :=
  ae_sliceNorm_eq_zero_iff (ν := Measure.dirac ()) (μ := Measure.dirac ())
    (lo := -1) (hi := 1) (b₀ := 1) (κ := 1) (d := fun _ => -3) (u := fun _ => 1) (l := fun _ => 1)
    (by norm_num) one_pos one_pos zero_le_one (memLp_const _)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by norm_num) active_subgradient active_vi

/-- The explicit subgradient formula at the active witness: `λ = u / ‖u‖`. -/
example : ∀ᵐ t ∂(Measure.dirac ()),
    sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (1 : ℝ)) t ≠ 0 →
      ∀ᵐ x ∂(Measure.dirac ()), (fun _ : Unit × Unit => (1 : ℝ)) (t, x) =
        (fun _ : Unit × Unit => (1 : ℝ)) (t, x) /
          sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (1 : ℝ)) t :=
  by
  have h := active_subgradient.ae_eq_div_sliceNorm (memLp_const (1 : ℝ))
  exact h

/-- Inactive witness: `u = 0` with `λ = 1/2` is a subgradient of `g_T`. -/
theorem inactive_subgradient : IsTimeL1L2Subgradient (Measure.dirac ()) (Measure.dirac ())
    (fun _ => 0) (fun _ => 1 / 2) := by
  refine ⟨memLp_const _, fun v _ => ?_⟩
  rw [timeL1L2Norm_unit, timeL1L2Norm_unit, integral_unit]
  simp only [abs_zero, sub_zero, zero_add]
  have := le_abs_self (v ((), ()))
  have := neg_abs_le (v ((), ()))
  nlinarith [abs_nonneg (v ((), ()))]

/-- Inactive witness: `u = 0` solves the variational inequality for `d = -1/2`, `κ = b₀ = 1`. -/
theorem inactive_vi : ∀ v : Unit × Unit → ℝ,
    AEStronglyMeasurable v ((Measure.dirac ()).prod (Measure.dirac ())) →
    (∀ᵐ z ∂((Measure.dirac ()).prod (Measure.dirac ())), v z ∈ Icc (-1 : ℝ) 1) →
    0 ≤ ∫ z, ((fun _ => (-1 / 2 : ℝ)) z + 1 * (fun _ => (1 / 2 : ℝ)) z +
      1 * (fun _ => (0 : ℝ)) z) * (v z - (fun _ => (0 : ℝ)) z)
        ∂((Measure.dirac ()).prod (Measure.dirac ())) := by
  intro v _ _
  rw [integral_unit]
  norm_num

/-- The sparsity equivalence at the inactive witness, where `‖d‖ = 1/2 ≤ κ = 1`. -/
example : ∀ᵐ t ∂(Measure.dirac ()),
    sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (0 : ℝ)) t = 0 ↔
      sliceNorm (Measure.dirac ()) (fun _ : Unit × Unit => (-1 / 2 : ℝ)) t ≤ 1 :=
  ae_sliceNorm_eq_zero_iff (ν := Measure.dirac ()) (μ := Measure.dirac ())
    (lo := -1) (hi := 1) (b₀ := 1) (κ := 1) (d := fun _ => -1 / 2) (u := fun _ => 0)
    (l := fun _ => 1 / 2) (by norm_num) one_pos one_pos zero_le_one
    (memLp_const _) aestronglyMeasurable_const (ae_of_all _ fun _ => by norm_num)
    inactive_subgradient inactive_vi

end MathlibExtTest.Analysis.Optimization.DirectionalSparsity

end
