/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToManyOrders
import Mathlib.Tactic

/-!
# Tests for Blair's order and the preference order on many-to-many pre-matchings

Two workers and one firm. Each worker prefers the firm to nobody.

* A firm with complementary preferences ranks both workers first, then worker `0`, then worker
  `1`, then nobody. It prefers `{0}` to `{1}`, but would keep both from `{0, 1}`, so `{0}` is not
  above `{1}` in Blair's relation: the pre-matching giving the firm `{1}` is below the one giving
  it `{0}` in the preference order, but not in Blair's order.
* A firm that ranks worker `0` alone first, then both, then worker `1`, then nobody, would keep
  `{0}` from `{0, 1}`: there the two pre-matchings are ordered by Blair's order, hence, by the
  theorem, by the preference order. For this firm the pre-matching giving it both workers is not
  choice-closed.
* The general statements: the preference order is a lattice, and `≤_{B,W}` is the reverse of
  Blair's order.
* Blair's relation need not be transitive: a firm over three workers that ranks `{0, 2}` first, then
  `{0}`, `{1}` and `{2}`, has `{0}` above `{1}` and `{1}` above `{2}` in Blair's relation, but not
  `{0}` above `{2}`, as it would keep both from `{0, 2}`.
-/

namespace MathlibExt.GameTheory.ManyToManyOrdersTests

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

/-- The strict total order of an injective rank function, smaller ranks first. -/
def ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total {a b} hab := by
    rcases lt_trichotomy (r a) (r b) with h | h | h
    · exact Or.inl h
    · exact absurd (hr h) hab
    · exact Or.inr h

/-- A worker's ranks: the firm first, then nobody. -/
def rankWorker : Finset (Fin 1) → ℕ := fun A => if A = {0} then 0 else 1

theorem rankWorker_injective : Function.Injective rankWorker := by decide

/-- A worker who prefers the firm to nobody. -/
def wantsFirm : StrictTotalOrder (Finset (Fin 1)) := ofRank rankWorker rankWorker_injective

/-- The complementary firm's ranks: both workers, then worker `0`, then worker `1`, then nobody. -/
def rankComp : Finset (Fin 2) → ℕ := fun A =>
  if A = {0, 1} then 0 else if A = {0} then 1 else if A = {1} then 2 else 3

theorem rankComp_injective : Function.Injective rankComp := by decide

/-- A firm with complementary preferences. -/
def compFirm : StrictTotalOrder (Finset (Fin 2)) := ofRank rankComp rankComp_injective

/-- The other firm's ranks: worker `0`, then both workers, then worker `1`, then nobody. -/
def rankFirst : Finset (Fin 2) → ℕ := fun A =>
  if A = {0} then 0 else if A = {0, 1} then 1 else if A = {1} then 2 else 3

theorem rankFirst_injective : Function.Injective rankFirst := by decide

/-- A firm that prefers worker `0` alone to both workers. -/
def firstFirm : StrictTotalOrder (Finset (Fin 2)) := ofRank rankFirst rankFirst_injective

/-- The market with the complementary firm. -/
def compMarket : Market (Fin 2) (Fin 1) := ⟨fun _ => wantsFirm, fun _ => compFirm⟩

/-- The market with the other firm. -/
def firstMarket : Market (Fin 2) (Fin 1) := ⟨fun _ => wantsFirm, fun _ => firstFirm⟩

/-- The pre-matching giving the firm worker `0` and the workers no firm. -/
def ν₀ : PreMatching (Fin 2) (Fin 1) := ⟨fun _ => {0}, fun _ => ∅⟩

/-- The pre-matching giving the firm worker `1` and the workers no firm. -/
def ν₁ : PreMatching (Fin 2) (Fin 1) := ⟨fun _ => {1}, fun _ => ∅⟩

/-- The pre-matching giving the firm both workers and the workers no firm. -/
def ν₂ : PreMatching (Fin 2) (Fin 1) := ⟨fun _ => {0, 1}, fun _ => ∅⟩

theorem union_zero_one : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide

theorem choice_compFirm_pair : choice compFirm {0, 1} = {0, 1} := by
  refine choice_eq_of_forall_lt compFirm subset_rfl fun T _ hne => ?_
  change rankComp {0, 1} < rankComp T
  simp only [rankComp, hne, ↓reduceIte]
  split_ifs <;> norm_num

theorem choice_firstFirm_pair : choice firstFirm {0, 1} = {0} := by
  refine choice_eq_of_forall_lt firstFirm (by decide) fun T _ hne => ?_
  change rankFirst {0} < rankFirst T
  simp only [rankFirst, hne, ↓reduceIte]
  split_ifs <;> norm_num

theorem choice_empty {α : Type*} (P : StrictTotalOrder (Finset α)) : choice P ∅ = ∅ :=
  subset_empty.mp (choice_subset P ∅)

/-! ### The complementary firm: the preference order without Blair's order -/

/-- The complementary firm prefers `{0}` to `{1}`. -/
theorem weakPref_compFirm : WeakPref compFirm {0} {1} :=
  weakPref_iff.mpr (Or.inr (show rankComp {0} < rankComp {1} by decide))

/-- But it would keep both workers from `{0, 1}`, so `{0}` is not above `{1}` in Blair's relation.
-/
theorem not_blairWeakPref_compFirm : ¬ BlairWeakPref compFirm {0} {1} := by
  rintro (h | h)
  · exact absurd h (by decide)
  · rw [union_zero_one, choice_compFirm_pair] at h
    exact absurd h (by decide)

/-- `ν₁ ≤ ν₀` in the preference order. -/
theorem prefLE_comp : compMarket.PrefLE ν₁ ν₀ :=
  ⟨fun _ => weakPref_compFirm, fun _ => weakPref_iff.mpr (Or.inl rfl)⟩

/-- But not in Blair's order: the preference order does not refine Blair's order. -/
example : ¬ compMarket.BlairLE ν₁ ν₀ := fun h => not_blairWeakPref_compFirm (h.1 0)

/-! ### The other firm: Blair's order, hence the preference order -/

/-- `ν₁ ≤_B ν₀`: the firm would keep exactly `{0}` from `{0, 1}`. -/
theorem blairLE_first : firstMarket.BlairLE ν₁ ν₀ := by
  refine ⟨fun _ => Or.inr ?_, fun _ => Or.inl rfl⟩
  change {0} = choice firstFirm ({0} ∪ {1})
  rw [union_zero_one, choice_firstFirm_pair]

/-- Hence, by the theorem, `ν₁ ≤ ν₀` in the preference order. -/
example : firstMarket.PrefLE ν₁ ν₀ := firstMarket.prefLE_of_blairLE blairLE_first

/-- The reverse order `≤_{B,W}` has `ν₀ ≤_{B,W} ν₁`. -/
example : firstMarket.BlairLEW ν₀ ν₁ := (firstMarket.blairLEW_iff ν₀ ν₁).mpr blairLE_first

/-! ### Choice-closed and acceptable pre-matchings -/

/-- `ν₀` is choice-closed for the other firm: the firm keeps worker `0`. -/
example : firstMarket.IsChoiceClosed ν₀ := by
  refine ⟨fun _ => ?_, fun _ => choice_empty _⟩
  refine choice_eq_of_forall_lt firstFirm subset_rfl fun T hT hne => ?_
  have hT0 : T = ∅ := by
    rcases subset_singleton_iff.mp hT with h | h
    · exact h
    · exact absurd h hne
  subst hT0
  change rankFirst {0} < rankFirst ∅
  decide

/-- `ν₂` is not choice-closed for the other firm, which would keep only worker `0`. -/
example : ¬ firstMarket.IsChoiceClosed ν₂ := fun h => by
  have h0 := h.1 0
  change choice firstFirm {0, 1} = {0, 1} at h0
  rw [choice_firstFirm_pair] at h0
  exact absurd h0 (by decide)

/-- `ν₂` is acceptable for the other firm: every agent weakly prefers its set to nobody. -/
example : firstMarket.IsAcceptable ν₂ :=
  ⟨fun _ => weakPref_iff.mpr (Or.inr (show rankFirst {0, 1} < rankFirst ∅ by decide)),
    fun _ => weakPref_iff.mpr (Or.inl rfl)⟩

/-! ### The general statements -/

/-- The preference order is a partial order, with join and meet. -/
example {W F : Type*} (m : Market W F) (ν ν' : PreMatching W F) :
    m.PrefLE ν (m.prefJoin ν ν') ∧ m.PrefLE (m.prefMeet ν ν') ν' :=
  ⟨((m.prefLE_lattice).2.1 ν ν').1, ((m.prefLE_lattice).2.2 ν ν').2.1⟩

/-- The join of `ν₀` and `ν₁` for the complementary firm gives it its better set, `{0}`. -/
example : (compMarket.prefJoin ν₀ ν₁).workers 0 = {0} :=
  @min_eq_left _ (prefOrder compFirm) _ _ weakPref_compFirm

/-! ### Blair's relation need not be transitive -/

/-- The ranks of a firm over three workers: `{0, 2}`, then `{0}`, `{1}`, `{2}`, then the rest. -/
def rankNT : Finset (Fin 3) → ℕ := fun A =>
  if A = {0, 2} then 0 else if A = {0} then 1 else if A = {1} then 2 else if A = {2} then 3
  else if A = ∅ then 4 else if A = {0, 1} then 5 else if A = {1, 2} then 6 else 7

theorem rankNT_injective : Function.Injective rankNT := by decide

/-- A firm whose preference is not substitutable: workers `0` and `2` are complements. -/
def ntFirm : StrictTotalOrder (Finset (Fin 3)) := ofRank rankNT rankNT_injective

/-- `{0}` is above `{1}` and `{1}` above `{2}` in Blair's relation, but `{0}` is not above `{2}`. -/
example : BlairWeakPref ntFirm {0} {1} ∧ BlairWeakPref ntFirm {1} {2} ∧
    ¬ BlairWeakPref ntFirm {0} {2} := by
  have h01 : choice ntFirm {0, 1} = {0} := choice_eq_of_forall_lt ntFirm (by decide)
    (show ∀ T ⊆ ({0, 1} : Finset (Fin 3)), T ≠ {0} → rankNT {0} < rankNT T by decide)
  have h12 : choice ntFirm {1, 2} = {1} := choice_eq_of_forall_lt ntFirm (by decide)
    (show ∀ T ⊆ ({1, 2} : Finset (Fin 3)), T ≠ {1} → rankNT {1} < rankNT T by decide)
  have h02 : choice ntFirm {0, 2} = {0, 2} := choice_eq_of_forall_lt ntFirm subset_rfl
    (show ∀ T ⊆ ({0, 2} : Finset (Fin 3)), T ≠ {0, 2} → rankNT {0, 2} < rankNT T by decide)
  refine ⟨Or.inr ?_, Or.inr ?_, ?_⟩
  · rw [show ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} by decide, h01]
  · rw [show ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} by decide, h12]
  · rintro (h | h)
    · exact absurd h (by decide)
    · rw [show ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} by decide, h02] at h
      exact absurd h (by decide)

end MathlibExt.GameTheory.ManyToManyOrdersTests
