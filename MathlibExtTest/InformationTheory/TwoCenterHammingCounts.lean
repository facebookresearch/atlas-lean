/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoCenterHammingCounts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Joint shells, asymmetric balls and repeated labels

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and Proposition 5.5, pp. 133–134; these small binary and ternary overlap counts and labeled examples are tests of the refinements derived here.
-/

open Finset InformationTheory.TwoCenter
private def a : Fin 3 → Fin 3 := ![0, 0, 0]
private def b : Fin 3 → Fin 3 := ![1, 1, 0]

-- A ternary pair with two disagreements and one agreement. A third letter contributes
-- even at disagreement positions: the (2,2) coefficient is five, not the binary value two.
example : ((profile 3 3 2).coeff 2).coeff 2 = 5 := by
  simpa only [Fintype.card_fin, show hammingDist a b = 2 by decide] using
    ((shell a b 2 2).trans (by decide))
example : ((profile 2 3 2).coeff 2).coeff 2 = 2 := by
  let u : Fin 3 → Bool := ![false, false, false]; let v : Fin 3 → Bool := ![true, true, false]
  simpa only [Fintype.card_bool, show hammingDist u v = 2 by decide] using
    ((shell u v 2 2).trans (by decide))

-- The asymmetric closed radii (1,2) include five ternary words, but making the first
-- radius strict drops all four distance-one words, leaving just the first center.
example : (univ.filter fun z ↦ hammingDist a z ≤ 1 ∧ hammingDist b z ≤ 2).card = 5 ∧
    (univ.filter fun z ↦ hammingDist a z < 1 ∧ hammingDist b z ≤ 2).card = 1 := by decide
example : ¬ admissible 2 2 1 1 1 ∧ admissible 3 2 1 1 1 ∧ ¬ admissible 2 3 2 3 3 := by
  unfold admissible; decide

-- Duplicate labels at positive threshold cannot be uniquely decoded; at zero the
-- correctness requirement is empty. At threshold one the duplicate pair requires two slots.
private def enc (_ : Bool) := a
example : ¬ ∃ dec : (Fin 3 → Fin 3) → Bool, ∀ i z, hammingDist (enc i) z < 1 → dec z = i := by
  rw [unique_iff]; intro h; have H := h false true (by decide); simp [enc] at H
example : ∃ dec : (Fin 3 → Fin 3) → Bool, ∀ i z, hammingDist (enc i) z < 0 → dec z = i := by
  exact (unique_iff enc 0).mpr (by simp)
example : (univ.filter fun i ↦ hammingDist (enc i) a < 1).card = 2 := by decide

-- The ball-count theorems on the same ternary centers: closed radii `(1,2)` give five words,
-- strict thresholds `(1,3)` give one, a zero strict threshold gives none, and a coefficient
-- beyond the word length vanishes.
example : ∑ i ∈ range 2, ∑ j ∈ range 3, ((profile 3 3 2).coeff j).coeff i = 5 := by
  simpa only [Fintype.card_fin, show hammingDist a b = 2 by decide] using
    ((overlap a b 1 2).symm.trans (by decide))
example : ∑ i ∈ range 1, ∑ j ∈ range 3, ((profile 3 3 2).coeff j).coeff i = 1 := by
  simpa only [Fintype.card_fin, show hammingDist a b = 2 by decide] using
    ((strict_count a b 1 3).symm.trans (by decide))
example : (univ.filter fun z ↦ hammingDist a z < 0 ∧ hammingDist b z < 2).card = 0 := by
  rw [strict_count]; simp
example : ((profile 3 3 2).coeff 0).coeff 4 = 0 := by
  simpa only [Fintype.card_fin, show hammingDist a b = 2 by decide] using
    ((shell a b 4 0).trans (by decide))
