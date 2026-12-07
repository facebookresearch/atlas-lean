/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.LaplaceMaximum
import Mathlib.Tactic.NormNum

/-! # Tests for the maximum of absolute values of Laplace variables

* The absolute value of a Laplace variable of scale `2` has the exponential law of rate `1/2`.
* With two independent Laplace variables of scale `1`, the largest absolute value is at most
  `log 2` with probability `1/4`, and exceeds `log 2` with probability `3/4`.
* Clause 1 of the main theorem gives the standard Laplace law of `log (W / Z)`.
* Negative witness: at `x = -1` the expression `(1 - e^{-x}) ^ 1` is negative, so it is no
  probability and the hypothesis `0 ≤ x` cannot be dropped.
-/

open MeasureTheory Set ProbabilityTheory

example : (laplaceMeasure 0 2).map (fun x => |x|) = expMeasure 2⁻¹ :=
  map_abs_laplaceMeasure (by norm_num)

example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 2 → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (laplaceMeasure 0 1) P) (hind : iIndepFun X P) :
    P.real {ω | ⨆ i, |X i ω| ≤ Real.log 2} = 1 / 4 := by
  rw [measureReal_iSup_abs_le one_pos (by norm_num) hX hind (Real.log_nonneg (by norm_num)),
    div_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 2 → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (laplaceMeasure 0 1) P) (hind : iIndepFun X P) :
    P.real {ω | Real.log 2 < ⨆ i, |X i ω|} = 3 / 4 := by
  rw [((laplace_null_of_max_abs (P := P) one_pos (n := 2) (by norm_num)).2 X hX
    hind).2.2.2 (Real.log 2) (Real.log_nonneg (by norm_num)), div_one, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

-- Clause 1: the differential score of two independent uniform p-values is standard Laplace.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Z : Ω → ℝ}
    (hW : HasLaw W (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hZ : HasLaw Z (volume.restrict (Icc (0 : ℝ) 1)) P) (hind : IndepFun W Z P) :
    HasLaw (fun ω => Real.log (W ω / Z ω)) (laplaceMeasure 0 1) P :=
  (laplace_null_of_max_abs (P := P) (b := 1) one_pos (n := 1) (by norm_num)).1 W Z hW hZ hind

-- Negative witness: the formula is negative at `x = -1`, so it is no probability there.
example : (1 - Real.exp (-(-1 : ℝ) / 1)) ^ 1 < 0 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num
