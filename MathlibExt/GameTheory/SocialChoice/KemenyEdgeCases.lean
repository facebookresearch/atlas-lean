/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.KemenyAgreement

/-!
# Kemeny rankings: few alternatives and no voters

Boundary cases of the Kemeny scores of `MathlibExt.GameTheory.SocialChoice.KemenyAgreement`, for
an arbitrary finite set of alternatives.

* With at most one alternative no pair of alternatives is
  ranked (`StrictTotalOrder.not_lt_of_card_le_one`), so the ranking is unique
  (`StrictTotalOrder.exists_forall_eq_of_card_le_one`), and the Kendall
  tau distance and the pairwise agreement of any two rankings are both `0`
  (`kendallTau_eq_zero_of_card_le_one`, `pairAgreement_eq_zero_of_card_le_one`).
* With no voters, every ranking has Kemeny score `0` and agreement score `0`
  (`kemenyScore_of_isEmpty`, `kemenyAgreement_of_isEmpty`), so every ranking is a Kemeny ranking
  (`kemenyRankings_of_isEmpty`).
-/

@[expose] public section

namespace MathlibExt.Order.StrictTotalOrder

/-- With at most one element, a strict total order relates no pair. -/
theorem not_lt_of_card_le_one {α : Type*} [Fintype α] (h : Fintype.card α ≤ 1)
    (r : StrictTotalOrder α) (x y : α) : ¬ r.lt x y := by
  intro hxy
  rw [Fintype.card_le_one_iff] at h
  rw [h x y] at hxy
  exact r.irrefl y hxy

/-- With at most one element, all strict total orders are equal. -/
theorem eq_of_card_le_one {α : Type*} [Fintype α] (h : Fintype.card α ≤ 1)
    (r s : StrictTotalOrder α) : r = s := by
  ext x y
  exact iff_of_false (not_lt_of_card_le_one h r x y) (not_lt_of_card_le_one h s x y)

/-- With at most one element, there is exactly one strict total order. -/
theorem exists_forall_eq_of_card_le_one {α : Type*} [Fintype α] (h : Fintype.card α ≤ 1) :
    ∃ r : StrictTotalOrder α, ∀ s, s = r := by
  have hs := Fintype.card_le_one_iff.mp h
  let r : StrictTotalOrder α :=
    ⟨fun _ _ => False, fun _ hx => hx, fun hxy _ => hxy, fun {x y} hne => (hne (hs x y)).elim⟩
  exact ⟨r, fun s => eq_of_card_le_one h s r⟩

end MathlibExt.Order.StrictTotalOrder

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.Order
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

variable {Alt : Type*} [Fintype Alt]

/-- With at most one alternative, any two rankings are at Kendall tau distance `0`. -/
theorem kendallTau_eq_zero_of_card_le_one [DecidableEq Alt] (h : Fintype.card Alt ≤ 1)
    (r s : StrictTotalOrder Alt) : kendallTau r s = 0 :=
  kendallTau_eq_zero_iff.mpr (StrictTotalOrder.eq_of_card_le_one h r s)

/-- With at most one alternative, any two rankings agree on `0` pairs. -/
theorem pairAgreement_eq_zero_of_card_le_one (h : Fintype.card Alt ≤ 1)
    (r s : StrictTotalOrder Alt) : pairAgreement r s = 0 := by
  have hle := pairAgreement_le r s
  rw [Nat.choose_eq_zero_of_lt (by omega)] at hle
  exact Nat.le_zero.mp hle

variable {Voter : Type*} [Fintype Voter] [IsEmpty Voter]

/-- With no voters, every ranking has Kemeny score `0`. -/
theorem kemenyScore_of_isEmpty [DecidableEq Alt] (P : Profile Alt Voter)
    (r : StrictTotalOrder Alt) : kemenyScore P r = 0 := by
  simp [kemenyScore]

/-- With no voters, every ranking has Kemeny agreement score `0`. -/
theorem kemenyAgreement_of_isEmpty (P : Profile Alt Voter) (r : StrictTotalOrder Alt) :
    kemenyAgreement P r = 0 := by
  simp [kemenyAgreement]

/-- With no voters, every ranking is a Kemeny ranking. -/
theorem kemenyRankings_of_isEmpty [DecidableEq Alt] (P : Profile Alt Voter) :
    kemenyRankings P = Set.univ := by
  ext r
  simp only [Set.mem_univ, iff_true]
  intro s
  rw [kemenyScore_of_isEmpty, kemenyScore_of_isEmpty]

end MathlibExt.GameTheory.SocialChoice
