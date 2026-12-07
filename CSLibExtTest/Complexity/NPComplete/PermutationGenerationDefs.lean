/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PermutationGenerationDefs

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PermutationGenerationInstance) :
    permutationGenerationDec (bitEncode i) = true ↔ WellFormed i ∧ PermutationGenerationFeasible i := by
  simp [permutationGenerationDec, bitDecode_bitEncode]

/-- The identity on one element, with the subset `{0}`. -/
private abbrev idOne : PermutationGenerationInstance := ([0], [[0]])

/-- The swap of two elements, with the subset `{0}`. -/
private abbrev swapTwo : PermutationGenerationInstance := ([1, 0], [[0]])

/-- The identity generates the identity. -/
private theorem idOne_feasible : PermutationGenerationFeasible idOne := by
  refine ⟨fun _ => 1, fun _ _ _ => rfl, fun x => ?_⟩
  obtain ⟨x, hx⟩ := x
  obtain rfl : x = 0 := by have : x < 1 := hx; omega
  rfl

/-- A permutation of two elements fixing `1` also fixes `0`, so it cannot swap them. -/
private theorem swapTwo_not_feasible : ¬ PermutationGenerationFeasible swapTwo := by
  rintro ⟨τ, hfix, hres⟩
  let z : Fin swapTwo.2.length := ⟨0, by decide⟩
  let a : Fin swapTwo.1.length := ⟨0, by decide⟩
  let b : Fin swapTwo.1.length := ⟨1, by decide⟩
  have hb : τ z b = b := hfix z b (by decide)
  have ha : τ z a = a := by
    have hne : τ z a ≠ b := fun h => absurd ((τ z).injective (h.trans hb.symm)) (by decide)
    have two : ∀ y : Fin swapTwo.1.length, y ≠ ⟨1, by decide⟩ → y = ⟨0, by decide⟩ := by
      decide
    exact two _ hne
  have := hres a
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at this
  rw [show (0 : Fin swapTwo.2.length) = z from rfl, ha] at this
  exact absurd this (by decide)

/-- The decision problem accepts the identity on one element. -/
example : permutationGenerationDec (bitEncode idOne) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, idOne_feasible⟩

/-- It rejects the swap of two elements with the subset `{0}`, a well-formed instance. -/
example : WellFormed swapTwo ∧ permutationGenerationDec (bitEncode swapTwo) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [permutationGenerationDec, bitDecode_bitEncode, swapTwo_not_feasible]⟩

/-- It rejects no subset: the empty product is the identity, so the identity on one element is
generated, and only the requirement of a subset rejects it. -/
example : PermutationGenerationFeasible (([0], []) : PermutationGenerationInstance) ∧
    permutationGenerationDec (bitEncode (([0], []) : PermutationGenerationInstance)) = false := by
  have hw : ¬ WellFormed (([0], []) : PermutationGenerationInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun k => k.elim0, fun k => k.elim0, fun x => ?_⟩, by
    simp [permutationGenerationDec, bitDecode_bitEncode, hw]⟩
  obtain ⟨x, hx⟩ := x
  obtain rfl : x = 0 := by have : x < 1 := hx; omega
  rfl

/-- A lone continuation bit is a truncated instance encoding. -/
example : permutationGenerationDec [true] = false := by
  have h : bitDecode (α := PermutationGenerationInstance) [true] = none := rfl
  simp [permutationGenerationDec, h]

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
