/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.KeySourceExtraction
import Mathlib.Tactic.NormNum

/-!
# A biased binary pad saturates the factor of two

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.10(1), p. 208, asks for the factor-two secrecy bound. The
nonuniform binary example and the two matching test discrepancies are computed here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.KeySourceExtraction Finset

namespace KeySourceExtractionTest

/-- **Sharp one-time secrecy for a biased bit.** Identity extraction from a key biased three
to one has error one quarter. XOR is correctly decryptable; its two ciphertext laws differ
on the singleton false event by one half. On this same example coloring by the identity
extracts a perfect bit for each fixed key and uniformly random message.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.10(1)–(2), p. 208, asks for extraction/encryption
implications. The strict biased-key diagnostic and the common coloring here are local examples. -/
theorem biased_bit :
    let p : Law Bool := ⟨fun x ↦ if x then 1 / 4 else 3 / 4,
      fun x ↦ by cases x <;> norm_num, by norm_num [Fintype.sum_bool]⟩
    let enc := fun k u : Bool ↦ k ^^ u
    Extracts {p} id (1 / 4) ∧ |event p id {false} - 1 / 2| = 1 / 4 ∧
      (∀ k u, enc k (enc k u) = u) ∧ Secret {p} enc (1 / 2) ∧
      |event p (enc · false) {false} - event p (enc · true) {false}| = 1 / 2 ∧
      ∀ k T, event (uniform Bool) (enc k) T = T.card / (2 : ℝ) := by
  intro p enc
  have allEvents (T : Finset Bool) : T = ∅ ∨ T = {false} ∨ T = {true} ∨ T = univ := by
    by_cases hf : false ∈ T <;> by_cases ht : true ∈ T
    · right; right; right; ext x; cases x <;> simp [*]
    · right; left; ext x; cases x <;> simp [*]
    · right; right; left; ext x; cases x <;> simp [*]
    · left; ext x; cases x <;> simp [*]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl T; rcases allEvents T with rfl | rfl | rfl | rfl <;>
      norm_num [event, p, Fintype.sum_bool]
  · norm_num [event, p, Fintype.sum_bool]
  · intro k u; cases k <;> cases u <;> rfl
  · rintro _ rfl u w T; rcases allEvents T with rfl | rfl | rfl | rfl <;>
      cases u <;> cases w <;> norm_num [event, p, enc, Fintype.sum_bool]
  · norm_num [event, p, enc, Fintype.sum_bool]
  · intro k T; rcases allEvents T with rfl | rfl | rfl | rfl <;> cases k <;>
      norm_num [event, uniform, enc, Fintype.sum_bool]

end KeySourceExtractionTest
