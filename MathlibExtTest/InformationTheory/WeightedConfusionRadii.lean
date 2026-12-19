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

-- The same encoder and prices fail at eight: changing only the first coordinate of one
-- constant word costs eight from it and two from the other.
example : cost heavy (enc true) ![true,false,false] = 2 ∧
    cost heavy (enc false) ![true,false,false] = 8 := by decide +kernel

example : ¬ ∃ f : (Fin 3 → Bool) → Bool, ∀ b r, cost heavy (enc b) r ≤ 8 → f r = b := by
  rw [decoder]; decide +kernel

-- With different price vectors the two words can be confused at zero cost, even when neither
-- sender can afford to change both positions. Test the actual received word, not just the formula.
example : let u : Fin 2 → ℕ := ![0,9]; let v : Fin 2 → ℕ := ![7,0]
    let r : Fin 2 → Bool := ![true,false]
    cost u (fun _ ↦ false) r = 0 ∧ cost v (fun _ ↦ true) r = 0 := by decide +kernel

-- The partition criterion of `overlap` gives the same conclusion: the first sender takes the
-- first position (price zero for it), the second sender the other one.
example : ∃ r : Fin 2 → Bool, cost ![0,9] (fun _ ↦ false) r ≤ 0 ∧
    cost ![7,0] (fun _ ↦ true) r ≤ 0 :=
  (overlap ![0,9] ![7,0] (fun _ ↦ false) (fun _ ↦ true) 0 0).mpr
    ⟨{0}, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Repeated prices: two distinct coordinates priced one reach the totals zero, one and two,
-- computed with the one-coordinate recurrence `insert_load`.
example : loads (fun _ : Fin 2 ↦ 1) univ = {0, 1, 2} := by
  rw [show (univ : Finset (Fin 2)) = insert 0 {1} by decide, insert_load _ _ _ (by decide)]
  decide +kernel

end WeightedConfusionRadiiTest
