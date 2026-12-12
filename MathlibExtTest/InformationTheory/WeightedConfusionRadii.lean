/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WeightedConfusionRadii
import Mathlib.Tactic

/-! # Different ambiguity thresholds at the same total cost

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §5.1, Proposition 5.5(1), p. 134, uses equal coordinate prices and open balls. These heterogeneous closed-budget examples are calculated here. -/

open MathlibExt.InformationTheory.WeightedConfusionRadii Finset
namespace WeightedConfusionRadiiTest

private def heavy : Fin 3 → ℕ := ![8,1,1]
private def splitPrice : Fin 3 → ℕ := ![4,3,3]
private def enc (b : Bool) : Fin 3 → Bool := fun _ ↦ b

-- Both distances are ten. Neither can split exactly in half; the best splits are 8+2 and 6+4.
example : cost heavy (enc false) (enc true) = 10 ∧ cost splitPrice (enc false) (enc true) = 10 ∧
    barrier heavy univ = 8 ∧ barrier splitPrice univ = 6 := by decide +kernel

-- The first decoder corrects seven units, even though seven exceeds half the distance.
example : ∃ f : (Fin 3 → Bool) → Bool, ∀ b r, cost heavy (enc b) r ≤ 7 → f r = b := by
  apply (decoder enc heavy 7).mpr; decide +kernel

example : ¬ ∃ f : (Fin 3 → Bool) → Bool, ∀ b r, cost splitPrice (enc b) r ≤ 6 → f r = b := by
  rw [decoder]; decide +kernel

-- With different price vectors the two words can be confused at zero cost, even when neither
-- sender can afford to change both positions. Test the actual received word, not just the formula.
example : let u : Fin 2 → ℕ := ![0,9]; let v : Fin 2 → ℕ := ![7,0]
    let r : Fin 2 → Bool := ![true,false]
    cost u (fun _ ↦ false) r = 0 ∧ cost v (fun _ ↦ true) r = 0 := by decide +kernel

end WeightedConfusionRadiiTest
