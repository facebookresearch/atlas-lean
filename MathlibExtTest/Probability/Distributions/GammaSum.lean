/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GammaSum
public import MathlibExt.Probability.Distributions.GammaMoments
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

/-!
# Tests for sums of independent gamma variables

The hypotheses hold for the two coordinates of a product of gamma laws. The sum of two
independent exponential variables of rate `r` has the gamma law of shape `2`, with tail
`e^{-r c} (1 + r c)`, and adding a third independent exponential variable gives shape `3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.GammaSum

/-- The two coordinates of a product of gamma laws with a common rate satisfy the hypotheses:
their sum has the gamma law with the sum of the shapes. -/
example {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    HasLaw (fun ω : Fin 2 → ℝ => ω 0 + ω 1) (gammaMeasure (a + b) r)
      (Measure.pi fun i : Fin 2 => gammaMeasure (![a, b] i) r) := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (gammaMeasure (![a, b] i) r) := by
    intro i
    fin_cases i
    exacts [isProbabilityMeasure_gammaMeasure ha hr, isProbabilityMeasure_gammaMeasure hb hr]
  have hind := iIndepFun_pi (μ := fun i : Fin 2 => gammaMeasure (![a, b] i) r)
    (X := fun _ x => x) (fun _ => aemeasurable_id)
  exact IndepFun.hasLaw_add_gammaMeasure ha hb hr
    (measurePreserving_eval (fun i : Fin 2 => gammaMeasure (![a, b] i) r) 0).hasLaw
    (measurePreserving_eval (fun i : Fin 2 => gammaMeasure (![a, b] i) r) 1).hasLaw
    (hind.indepFun (by decide : (0 : Fin 2) ≠ 1))

/-- Two independent exponential variables of rate `r`: `P(X + Y > c) = e^{-r c} (1 + r c)`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hX : HasLaw X (expMeasure r) μ)
    (hY : HasLaw Y (expMeasure r) μ) (hXY : IndepFun X Y μ) :
    μ.real {ω | c < X ω + Y ω} = Real.exp (-(r * c)) * (1 + r * c) := by
  have h := hXY.hasLaw_add_gammaMeasure one_pos one_pos hr hX hY
  rw [show {ω | c < X ω + Y ω} = {ω | c < (X + Y) ω} from rfl,
    h.measureReal_eq (p := fun x => c < x) measurableSet_Ioi]
  have ht := gammaMeasure_real_Ioi_natCast_add_one 1 hr hc
  norm_num [Finset.sum_range_succ] at ht
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  exact ht

/-- Three independent exponential variables of rate `r` add up to the gamma law of shape `3`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hX : HasLaw X (expMeasure r) μ) (hY : HasLaw Y (expMeasure r) μ)
    (hZ : HasLaw Z (expMeasure r) μ) (hXY : IndepFun X Y μ) (hXYZ : IndepFun (X + Y) Z μ) :
    HasLaw (X + Y + Z) (gammaMeasure 3 r) μ := by
  have h := hXYZ.hasLaw_add_gammaMeasure (by norm_num) one_pos hr
    (hXY.hasLaw_add_gammaMeasure one_pos one_pos hr hX hY) hZ
  norm_num at h
  exact h

end MathlibExtTest.Probability.Distributions.GammaSum
