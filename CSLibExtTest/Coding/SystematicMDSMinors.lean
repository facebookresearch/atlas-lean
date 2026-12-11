/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SystematicMDSMinors
import Mathlib.Algebra.Field.ZMod

/-! # Two systematic ternary codes with full parity-column supports -/

namespace Cslib.CodingTheory.SystematicMinorsTests

open SystematicMinors LinearCode Matrix Finset

private abbrev F := ZMod 3
private abbrev Block := Fin 2 → F
private abbrev Pos := Fin 2 ⊕ Fin 2
private def good : Matrix (Fin 2) (Fin 2) F := !![1, 1; 1, 2]
private def bad : Matrix (Fin 2) (Fin 2) F := !![1, 1; 1, 1]
private def G := (1 : Matrix (Fin 2) (Fin 2) F).fromCols good

-- The first code is [4,2,3]. Thus all six pairs of coordinates recover the whole message.
private lemma dgood : (ofGenerator G).minDist = 3 := by
  have hx : encode G ![1, 0] ∈ ofGenerator G := encode_mem_ofGenerator G _
  apply le_antisymm ((minDist_le hx (ofGenerator G).zero_mem (by decide)).trans (by decide))
  rw [minDist_eq_minWeight, le_minWeight_iff]
  rintro _ ⟨m, rfl⟩ hn
  have h : ∀ m : Block, encode G m ≠ 0 → 3 ≤ hammingNorm (encode G m) := by decide +kernel
  exact_mod_cast h m hn

example : ∀ S : Finset Pos, S.card = 2 → Function.Bijective (observe good S) :=
  (full_support_of_mds good (by change (3 : ℕ∞) ≤ (ofGenerator G).minDist; rw [dgood])).1

-- Knowing data symbol 1 and parity symbol 0 leaves a unique message in the good code.
private def mixed : Finset Pos := {Sum.inl 1, Sum.inr 0}

example : ∃! x : Block, observe good mixed x = observe good mixed ![2, 1] := by
  have h := (full_support_of_mds good (by change (3 : ℕ∞) ≤ (ofGenerator G).minDist; rw [dgood])).1
    mixed (by decide)
  exact ⟨![2, 1], rfl, fun x hx ↦ h.1 hx⟩

-- Nonzero entries are insufficient: if both data symbols are lost, the singular full parity
-- minor of the second code cannot distinguish 00 from 12, even with both parities retained.
private def parities : Finset Pos := (∅ : Finset (Fin 2)).disjSum univ

example : (∀ i j, bad i j ≠ 0) ∧ bad.det = 0 ∧ good.det ≠ 0 ∧
    ¬Function.Injective (observe bad parities) := by
  refine ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, ?_, ?_, fun h ↦ ?_⟩
  · rw [det_fin_two]; decide
  · rw [det_fin_two]; decide
  · exact (by decide : (0 : Block) ≠ ![1, 2]) (h (by decide))

end Cslib.CodingTheory.SystematicMinorsTests
