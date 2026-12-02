/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.IntegralDecreasingConvexComparison

/-!
# Comparison of integrals of decreasing convex functions: API checks

The hinge function `t ↦ max (1 - t) 0`, with a finite measure compared with itself and with the
nonnegativity conjunct.
-/

@[expose] public section

open MeasureTheory Set MetaMathlibExt

/-- The hinge `t ↦ max (1 - t) 0` is convex on `(0, ∞)`. -/
theorem IntegralDecreasingConvexComparisonTest.convexOn_hinge :
    ConvexOn ℝ (Ioi 0) (fun t : ℝ => max (1 - t) 0) :=
  ((convexOn_const 1 (convex_Ioi 0)).sub (concaveOn_id (convex_Ioi 0))).sup
    (convexOn_const 0 (convex_Ioi 0))

/-- The hinge `t ↦ max (1 - t) 0` is nonincreasing. -/
theorem IntegralDecreasingConvexComparisonTest.antitoneOn_hinge :
    AntitoneOn (fun t : ℝ => max (1 - t) 0) (Ioi 0) :=
  fun _ _ _ _ h => max_le_max (by linarith) le_rfl

/-- A finite measure compared with itself. -/
example (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (max (1 - t) 0) ∂μ ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (max (1 - t) 0) ∂μ :=
  (lintegral_le_of_antitoneOn_convexOn (fun _ => measure_ne_top μ _)
    (fun _ => measure_ne_top μ _) (fun _ _ => le_rfl)
    IntegralDecreasingConvexComparisonTest.convexOn_hinge
    IntegralDecreasingConvexComparisonTest.antitoneOn_hinge one_pos
    (fun t ht => max_eq_right (by linarith))).2

/-- The hinge is nonnegative on `(0, ∞)`, as the first conjunct says. -/
example (t : ℝ) (ht : 0 < t) : 0 ≤ max (1 - t) 0 :=
  (lintegral_le_of_antitoneOn_convexOn (μ := 0) (μ' := 0) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => le_rfl) IntegralDecreasingConvexComparisonTest.convexOn_hinge
    IntegralDecreasingConvexComparisonTest.antitoneOn_hinge one_pos
    (fun t ht => max_eq_right (by linarith))).1 t ht

#check @lintegral_le_of_antitoneOn_convexOn
