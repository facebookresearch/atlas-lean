/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCompleteResearchProgramDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumCompleteResearchProgramInstance) :
    minimumCompleteResearchProgramDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumCompleteResearchProgramFeasible i := by
  simp [minimumCompleteResearchProgramDec, bitDecode_bitEncode]

/-- One problem and no order, with bound `1`. -/
private abbrev one : MinimumCompleteResearchProgramInstance := (1, [], 1)

/-- Two incomparable problems, with bound `1`. -/
private abbrev two : MinimumCompleteResearchProgramInstance := (2, [], 1)

/-- The empty relation is a strict order. -/
private theorem strictOrder_nil (n B : ℕ) :
    IsStrictOrder (Fin n) (Lt ((n, [], B) : MinimumCompleteResearchProgramInstance)) where
  irrefl a h := by simp [Lt] at h
  trans a b c h := by simp [Lt] at h

/-- Classifying the one problem HARD settles it. -/
private theorem one_feasible : MinimumCompleteResearchProgramFeasible one := by
  refine ⟨Finset.univ, by simp, fun _ => true, fun y =>
    ⟨Or.inl ⟨y, Finset.mem_univ y, rfl, Or.inl rfl⟩, ?_⟩⟩
  rintro ⟨-, ⟨x, -, hx, -⟩⟩
  exact Bool.noConfusion hx

/-- With no order a problem is classified only by itself, so two problems need two. -/
private theorem two_not_feasible : ¬ MinimumCompleteResearchProgramFeasible two := by
  rintro ⟨X, hX, c, h⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ X := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [Finset.eq_univ_of_forall hall] at hX
    simp at hX
  rcases (h y).1 with ⟨x, hx, -, hxy⟩ | ⟨x, hx, -, hxy⟩
  · rcases hxy with rfl | hlt
    · exact hy hx
    · simp [Lt] at hlt
  · rcases hxy with rfl | hlt
    · exact hy hx
    · simp [Lt] at hlt

/-- The decision problem accepts one problem with bound `1`. -/
example : minimumCompleteResearchProgramDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨⟨by simp, strictOrder_nil 1 1⟩, one_feasible⟩

/-- It rejects two incomparable problems with bound `1`, a well-formed instance. -/
example : WellFormed two ∧ minimumCompleteResearchProgramDec (bitEncode two) = false :=
  ⟨⟨by simp, strictOrder_nil 2 1⟩, by
    simp [minimumCompleteResearchProgramDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a malformed feasible instance: with the pair `(0, 0)` the order is not
irreflexive, yet classifying `0` HARD still settles it, and only well formedness rejects it. -/
example : MinimumCompleteResearchProgramFeasible
      ((1, [(0, 0)], 1) : MinimumCompleteResearchProgramInstance) ∧
    minimumCompleteResearchProgramDec
      (bitEncode ((1, [(0, 0)], 1) : MinimumCompleteResearchProgramInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 1) : MinimumCompleteResearchProgramInstance) := by
    rintro ⟨-, h⟩
    exact h.irrefl 0 (by simp [Lt])
  refine ⟨⟨Finset.univ, by simp, fun _ => true, fun y =>
    ⟨Or.inl ⟨y, Finset.mem_univ y, rfl, Or.inl rfl⟩, ?_⟩⟩, by
    simp [minimumCompleteResearchProgramDec, bitDecode_bitEncode, hw]⟩
  rintro ⟨-, ⟨x, -, hx, -⟩⟩
  exact Bool.noConfusion hx

/-- Malformed: a pair names a problem out of range. -/
example : ¬ WellFormed ((1, [(0, 5)], 1) : MinimumCompleteResearchProgramInstance) := fun h =>
  absurd (h.1 (0, 5) (by simp)).2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumCompleteResearchProgramDec [true] = false := by
  have h : bitDecode (α := MinimumCompleteResearchProgramInstance) [true] = none := rfl
  simp [minimumCompleteResearchProgramDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram
