/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepresentationNumbersOfXSquaredPlusFourteenYSquaredByIdealClass

import Mathlib.Tactic

open MetaMathlibExt NumberField
open scoped nonZeroDivisors

open Classical in
example {K : Type*} [Field K] [NumberField K] (s : 𝓞 K)
    (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (B : ∀ i, b i = ![1, s] i) (S : s * s = -14) :
    ∃ g : ClassGroup (𝓞 K), orderOf g = 4 ∧ ∀ c, ∃ i : Fin 4, c = g ^ i.val := by
  obtain ⟨h, all, _, _⟩ :=
    representation_counts_discriminant_minus_fifty_six s b B S 225 (by decide)
  exact ⟨_, h, all⟩

example : Nat.card {z : ℤ × ℤ // z.1 ^ 2 + 14 * z.2 ^ 2 = 225} = 10 := by
  let F := ((Finset.Icc (-15 : ℤ) 15) ×ˢ (Finset.Icc (-4 : ℤ) 4)).filter
    (fun z ↦ z.1 ^ 2 + 14 * z.2 ^ 2 = 225)
  have eq (z : ℤ × ℤ) : z.1 ^ 2 + 14 * z.2 ^ 2 = 225 ↔ z ∈ F := by
    obtain ⟨x, y⟩ := z
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> by_contra! q <;>
        first
        | nlinarith [mul_nonneg (show 0 ≤ -x - 16 by omega) (show 0 ≤ -x + 16 by omega),
            sq_nonneg y]
        | nlinarith [mul_nonneg (show 0 ≤ x - 16 by omega) (show 0 ≤ x + 16 by omega),
            sq_nonneg y]
        | nlinarith [mul_nonneg (show 0 ≤ -y - 5 by omega) (show 0 ≤ -y + 5 by omega),
            sq_nonneg x]
        | nlinarith [mul_nonneg (show 0 ≤ y - 5 by omega) (show 0 ≤ y + 5 by omega),
            sq_nonneg x]
    · exact And.right
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq), Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel
