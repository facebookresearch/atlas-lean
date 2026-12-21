/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EqualRevenuePricing
import Mathlib.Tactic

open MeasureTheory Set MathlibExt.GameTheory.EqualRevenuePricing
open scoped ENNReal
open ProbabilityTheory (paretoMeasure)

namespace MathlibExtTest.EqualRevenuePricing

-- Against a pure tie, the two priority conventions really differ.
example : revenue true 3 3 = 3 ∧ revenue false 3 3 = 0 := by norm_num [revenue]

-- Against the atomless equilibrium law, the best response threshold is attained, and there
-- are best replies strictly above it. Prices below it earn strictly less in either role.
example (fav : Bool) :
    (∫⁻ q, revenue fav 1 q ∂paretoMeasure 2 1) = 1 ∧
    (∫⁻ q, revenue fav 2 q ∂paretoMeasure 2 1) = 2 ∧
    (∫⁻ q, revenue fav 200 q ∂paretoMeasure 2 1) = 2 := by
  rw [fixed_price (by norm_num) _ _ (by norm_num), fixed_price (by norm_num) _ _ (by norm_num),
    fixed_price (by norm_num) _ _ (by norm_num)]; norm_num

-- A rival using another scale is still a best reply if its entire support is above the scale.
example {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (fav : Bool) :
    (∫⁻ z, revenue fav z.1 z.2 ∂(paretoMeasure d 1).prod (paretoMeasure c 1)) =
      ENNReal.ofReal c := by
  have hd := hc.trans_le hcd
  have inst : IsProbabilityMeasure (paretoMeasure d 1) :=
    (price_equilibrium hd fav (Measure.dirac (1 : ℝ)) (by simp)).1
  have pos : ∀ᵐ p ∂paretoMeasure d 1, 0 < p :=
    (price_equilibrium hd fav (Measure.dirac (1 : ℝ)) (by simp)).2.1
  have own := price_equilibrium hd fav (paretoMeasure d 1) pos
  have ge := own.2.2.2.2.mp own.2.2.1
  exact (price_equilibrium hc fav (paretoMeasure d 1) pos).2.2.2.2.mpr
    (ge.mono fun _ h => hcd.trans h)

example : (∫⁻ p, ENNReal.ofReal p ∂paretoMeasure 2 1) = ⊤ ∧
    (∫⁻ z, revenue true z.1 z.2 ∂(paretoMeasure 2 1).prod (paretoMeasure 2 1)) = 2 := by
  simpa using infinite_quote_finite_revenue (by norm_num : (0 : ℝ) < 2) true

end MathlibExtTest.EqualRevenuePricing
