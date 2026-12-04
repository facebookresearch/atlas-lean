/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # The implicit monopoly price of Jin et al.'s three-buyer instance

In the three-buyer instance of Jin, Lu, Tang and Xiao (Theorem 3), the first two buyers are
`TRI(∞)` and `TRI(v₁, 1 / v₁²)`, and the third has the deterministic value `v₂` defined as the
root of

  `v₂ + v₁ / (1 + v₁ - v₁²) * log ((1 + v₁) ((v₁² - 1) v₂ + v₁) / (v₁³ (1 + v₂))) = 1`,

the equation that makes the reserve `v₂` earn exactly `1`. The paper indexes the buyers from
zero and reports both finite prices approximately, `v₁ ≈ 1.5699` and `v₂ ≈ 0.8399`. We take the
first finite monopoly price to be exactly `15699 / 10000` (`jinThreeV₁`).

The root is not replaced by a decimal. `exists_jinThreeRoot` proves, by the intermediate value
theorem and certified bounds on the logarithm, that the equation has a root in
`(0.83985, 0.83995)`, and `jinThreeV₂` is such a root. Every point of that open interval rounds
to `0.8399` at four decimal places, which is how the published value is recovered; this
observation is not itself a theorem here. Uniqueness of the root is not proved.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
SIAM J. Comput. (2020), §5, proof of Theorem 3.
-/

open Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The first finite monopoly price of the three-buyer instance, taken to be exactly
`v = 15699 / 10000` (the paper reports `v₁ ≈ 1.5699`). -/
noncomputable def jinThreeV₁ : ℝ := 15699 / 10000

/-- With `v = 15699 / 10000`, the rational function
`A(x) = (1 + v) ((v² - 1) x + v) / (v³ (1 + x))`, the argument of the logarithm in the defining
equation of `v₂`. -/
noncomputable def jinThreeRootArg (x : ℝ) : ℝ :=
  (jinThreeV₁ + 1) * ((jinThreeV₁ ^ 2 - 1) * x + jinThreeV₁) / (jinThreeV₁ ^ 3 * (x + 1))

/-- With `v = 15699 / 10000` and `A = jinThreeRootArg`, the function
`F(x) = x + v / (1 + v - v²) · log (A(x))`, the left side of the defining equation `F(v₂) = 1`. -/
noncomputable def jinThreeRootFun (x : ℝ) : ℝ :=
  x + jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) * Real.log (jinThreeRootArg x)

/-- Put `h = y - 1`, `P = h - h² / 2 + h³ / 3` and `R = |h|⁴ / (1 - |h|)`. If `|h| < 1`, then
`log y ≤ P + R`. Here `R` is a nonnegative bound on the absolute error `|log y - P|`, not the
signed Taylor remainder. -/
theorem log_le_taylor {y : ℝ} (hy : |1 - y| < 1) :
    Real.log y ≤ -(∑ i ∈ Finset.range 3, (1 - y) ^ (i + 1) / (i + 1)) +
      |1 - y| ^ 4 / (1 - |1 - y|) := by
  have h := Real.abs_log_sub_add_sum_range_le hy 3
  rw [sub_sub_cancel] at h
  linarith [(abs_le.mp h).2]

/-- Put `h = y - 1`, `P = h - h² / 2 + h³ / 3` and `R = |h|⁴ / (1 - |h|)`. If `|h| < 1`, then
`P - R ≤ log y`. Here `R` is a nonnegative bound on the absolute error `|log y - P|`, not the
signed Taylor remainder. -/
theorem taylor_le_log {y : ℝ} (hy : |1 - y| < 1) :
    -(∑ i ∈ Finset.range 3, (1 - y) ^ (i + 1) / (i + 1)) - |1 - y| ^ 4 / (1 - |1 - y|) ≤
      Real.log y := by
  have h := Real.abs_log_sub_add_sum_range_le hy 3
  rw [sub_sub_cancel] at h
  linarith [(abs_le.mp h).1]

theorem jinThreeRootArg_pos {x : ℝ} (hx : 0 ≤ x) : 0 < jinThreeRootArg x := by
  unfold jinThreeRootArg jinThreeV₁
  have : (0 : ℝ) < (15699 / 10000) ^ 2 - 1 := by norm_num
  positivity

theorem continuousOn_jinThreeRootFun : ContinuousOn jinThreeRootFun (Ici 0) := by
  have harg : ContinuousOn jinThreeRootArg (Ici 0) := by
    unfold jinThreeRootArg
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have : (0 : ℝ) < jinThreeV₁ := by unfold jinThreeV₁; norm_num
    have hx : (0 : ℝ) ≤ x := hx
    positivity
  unfold jinThreeRootFun
  exact continuousOn_id.add (continuousOn_const.mul
    (harg.log fun x hx => (jinThreeRootArg_pos hx).ne'))

theorem jinThreeRootFun_lo : jinThreeRootFun (16797 / 20000) < 1 := by
  have hy : |1 - jinThreeRootArg (16797 / 20000)| < 1 := by
    norm_num [jinThreeRootArg, jinThreeV₁, abs_lt]
  have h := log_le_taylor hy
  have hc : (0 : ℝ) < jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) := by
    unfold jinThreeV₁; norm_num
  unfold jinThreeRootFun
  calc (16797 / 20000 : ℝ) + jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) *
        Real.log (jinThreeRootArg (16797 / 20000))
      ≤ 16797 / 20000 + jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) *
        (-(∑ i ∈ Finset.range 3, (1 - jinThreeRootArg (16797 / 20000)) ^ (i + 1) / (i + 1)) +
          |1 - jinThreeRootArg (16797 / 20000)| ^ 4 /
            (1 - |1 - jinThreeRootArg (16797 / 20000)|)) := by gcongr
    _ < 1 := by
        norm_num [jinThreeRootArg, jinThreeV₁, Finset.sum_range_succ, abs_of_neg, abs_of_pos]

theorem jinThreeRootFun_hi : 1 < jinThreeRootFun (16799 / 20000) := by
  have hy : |1 - jinThreeRootArg (16799 / 20000)| < 1 := by
    norm_num [jinThreeRootArg, jinThreeV₁, abs_lt]
  have h := taylor_le_log hy
  have hc : (0 : ℝ) < jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) := by
    unfold jinThreeV₁; norm_num
  unfold jinThreeRootFun
  calc (1 : ℝ) < 16799 / 20000 + jinThreeV₁ / (1 + jinThreeV₁ - jinThreeV₁ ^ 2) *
        (-(∑ i ∈ Finset.range 3, (1 - jinThreeRootArg (16799 / 20000)) ^ (i + 1) / (i + 1)) -
          |1 - jinThreeRootArg (16799 / 20000)| ^ 4 /
            (1 - |1 - jinThreeRootArg (16799 / 20000)|)) := by
        norm_num [jinThreeRootArg, jinThreeV₁, Finset.sum_range_succ, abs_of_neg, abs_of_pos]
    _ ≤ _ := by gcongr

/-- **The defining equation of `v₂` has a root in `(0.83985, 0.83995)`.** With
`F = jinThreeRootFun`, there exists `x` in `(0.83985, 0.83995)` with `F(x) = 1`. -/
theorem exists_jinThreeRoot :
    ∃ x ∈ Ioo (16797 / 20000 : ℝ) (16799 / 20000), jinThreeRootFun x = 1 := by
  have hcont : ContinuousOn jinThreeRootFun (Icc (16797 / 20000) (16799 / 20000)) :=
    continuousOn_jinThreeRootFun.mono fun x hx => by
      have : (0 : ℝ) ≤ 16797 / 20000 := by norm_num
      exact this.trans hx.1
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num) hcont
    ⟨jinThreeRootFun_lo, jinThreeRootFun_hi⟩
  exact ⟨x, hx, hfx⟩

/-- The implicit monopoly price `v₂`: a root of the defining equation. -/
noncomputable def jinThreeV₂ : ℝ := exists_jinThreeRoot.choose

theorem jinThreeV₂_mem : jinThreeV₂ ∈ Ioo (16797 / 20000 : ℝ) (16799 / 20000) :=
  exists_jinThreeRoot.choose_spec.1

theorem jinThreeRootFun_jinThreeV₂ : jinThreeRootFun jinThreeV₂ = 1 :=
  exists_jinThreeRoot.choose_spec.2

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
