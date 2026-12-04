/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Stability

/-! # Matching with contracts: abstract choice functions

Choice functions as primitives, without assuming irrelevance of rejected contracts (IRC), as in
Aygün and Sönmez, *Matching with Contracts: Comment*, AER 103 (2013), 2050–2051.

* `ChoiceFn X`: a contractive choice function `choose S ⊆ S` on finite menus of contracts.
  `Substitutes`, `IRC` and `LawOfAggregateDemand` are properties, not fields.
  Substitutes is equivalent to monotone rejection (`substitutes_iff_reject_mono`), and
  substitutes with the law of aggregate demand implies IRC (`irc_of_substitutes_of_lad`).
* `ChoiceFn.ofRanked`: choice by a strict ranking of sets satisfies IRC.
* `ChoiceFn.topQ r q`: the `q` best available contracts in the ranked list `r`. It satisfies
  substitutes and, for a list without repetitions, the law of aggregate demand, hence IRC,
  including `q = 0`. It does not enforce one contract per doctor.
* `PreMarket`: a market whose hospital choices need not satisfy IRC or feasibility, with the same
  definitions of stability and of the operator `step` as `Market` (`Market.toPreMarket_isStable`,
  `Market.toPreMarket_step`). Used to show that the fixed-point characterization fails without
  IRC.
* `Market.Blocks`: a named blocking bundle, with `Market.isStable_iff_not_blocks`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset OrderDual

/-- A contractive choice function on finite menus. -/
structure ChoiceFn (X : Type*) [DecidableEq X] where
  /-- The chosen subset of a menu. -/
  choose : Finset X → Finset X
  choose_subset : ∀ S, choose S ⊆ S

namespace ChoiceFn

variable {X : Type*} [DecidableEq X] (C : ChoiceFn X)

/-- The rejected contracts. -/
def reject (S : Finset X) : Finset X := S \ C.choose S

/-- Substitutes: a contract chosen from a menu is chosen from every smaller menu containing it. -/
def Substitutes : Prop := ∀ S T : Finset X, S ⊆ T → C.choose T ∩ S ⊆ C.choose S

/-- Irrelevance of rejected contracts. -/
def IRC : Prop := ∀ S T : Finset X, C.choose T ⊆ S → S ⊆ T → C.choose S = C.choose T

/-- The law of aggregate demand. -/
def LawOfAggregateDemand : Prop :=
  ∀ S T : Finset X, S ⊆ T → (C.choose S).card ≤ (C.choose T).card

variable {C}

theorem mem_reject {S : Finset X} {x : X} : x ∈ C.reject S ↔ x ∈ S ∧ x ∉ C.choose S := by
  simp [reject]

/-- Substitutes is equivalent to monotone rejection. -/
theorem substitutes_iff_reject_mono :
    C.Substitutes ↔ ∀ S T : Finset X, S ⊆ T → C.reject S ⊆ C.reject T := by
  constructor
  · intro hs S T hST x hx
    rw [mem_reject] at hx ⊢
    exact ⟨hST hx.1, fun hT => hx.2 (hs S T hST (mem_inter.2 ⟨hT, hx.1⟩))⟩
  · intro hr S T hST x hx
    obtain ⟨hxT, hxS⟩ := mem_inter.1 hx
    by_contra hn
    exact (mem_reject.1 (hr S T hST (mem_reject.2 ⟨hxS, hn⟩))).2 hxT

/-- Substitutes and the law of aggregate demand imply IRC. -/
theorem irc_of_substitutes_of_lad (hs : C.Substitutes) (hl : C.LawOfAggregateDemand) :
    C.IRC := by
  intro S T hTS hST
  have hsub : C.choose T ⊆ C.choose S := by
    intro x hx
    exact hs S T hST (mem_inter.2 ⟨hx, hTS hx⟩)
  exact (eq_of_subset_of_card_le hsub (hl S T hST)).symm

/-! ### Choice from a strict ranking of sets -/

/-- Choice by a strict ranking of sets. -/
def ofRanked (L : List (Finset X)) : ChoiceFn X where
  choose := Market.rankedChoice L
  choose_subset := Market.rankedChoice_subset L

theorem ofRanked_irc (L : List (Finset X)) : (ofRanked L).IRC :=
  fun _ _ hTS hST => Market.rankedChoice_irc L hTS hST

/-! ### Responsive top-`q` choice -/

section TopQ

variable {α : Type*}

theorem mem_take_filter_of_imp {P Q : α → Bool} (hPQ : ∀ a, P a = true → Q a = true) {x : α} :
    ∀ {l : List α} {q : ℕ}, x ∈ (l.filter Q).take q → P x = true → x ∈ (l.filter P).take q
  | [], _, h, _ => by simp at h
  | _ :: _, 0, h, _ => by simp at h
  | a :: l, q + 1, h, hx => by
    cases hQa : Q a with
    | false =>
      have hPa : P a = false := by
        cases hp : P a
        · rfl
        · simp [hPQ a hp] at hQa
      rw [List.filter_cons_of_neg (by simp [hQa])] at h
      rw [List.filter_cons_of_neg (by simp [hPa])]
      exact mem_take_filter_of_imp hPQ h hx
    | true =>
      rw [List.filter_cons_of_pos hQa, List.take_succ_cons, List.mem_cons] at h
      cases hPa : P a with
      | true =>
        rw [List.filter_cons_of_pos hPa, List.take_succ_cons, List.mem_cons]
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (mem_take_filter_of_imp hPQ h hx)
      | false =>
        rw [List.filter_cons_of_neg (by simp [hPa])]
        rcases h with rfl | h
        · simp [hPa] at hx
        · exact List.take_subset_take_left _ (Nat.le_succ q) (mem_take_filter_of_imp hPQ h hx)

theorem length_filter_le_of_imp {P Q : α → Bool} (hPQ : ∀ a, P a = true → Q a = true) :
    ∀ l : List α, (l.filter P).length ≤ (l.filter Q).length
  | [] => le_rfl
  | a :: l => by
    have ih := length_filter_le_of_imp hPQ l
    cases hQa : Q a
    · have hPa : P a = false := by
        cases hp : P a
        · rfl
        · simp [hPQ a hp] at hQa
      rw [List.filter_cons_of_neg (by simp [hPa]), List.filter_cons_of_neg (by simp [hQa])]
      exact ih
    · rw [List.filter_cons_of_pos hQa]
      cases hPa : P a
      · rw [List.filter_cons_of_neg (by simp [hPa])]
        simp only [List.length_cons]
        omega
      · rw [List.filter_cons_of_pos hPa]
        simp only [List.length_cons]
        omega

end TopQ

/-- Responsive choice: the `q` best contracts of `S` in the ranked list `r`; contracts not on
`r` are unacceptable. -/
def topQ (r : List X) (q : ℕ) : ChoiceFn X where
  choose S := ((r.filter fun x => decide (x ∈ S)).take q).toFinset
  choose_subset S x hx := by
    have := List.mem_of_mem_take (List.mem_toFinset.1 hx)
    simpa using (List.mem_filter.1 this).2

theorem topQ_substitutes (r : List X) (q : ℕ) : (topQ r q).Substitutes := by
  intro S T hST x hx
  obtain ⟨hxT, hxS⟩ := mem_inter.1 hx
  simp only [topQ, List.mem_toFinset] at hxT ⊢
  exact mem_take_filter_of_imp
    (fun a ha => by simp only [decide_eq_true_eq] at ha ⊢; exact hST ha) hxT (by simpa using hxS)

theorem card_topQ {r : List X} (hr : r.Nodup) (q : ℕ) (S : Finset X) :
    ((topQ r q).choose S).card = min q (r.filter fun x => decide (x ∈ S)).length := by
  simp only [topQ]
  rw [List.toFinset_card_of_nodup ((hr.filter _).sublist (List.take_sublist _ _)),
    List.length_take]

theorem topQ_lad {r : List X} (hr : r.Nodup) (q : ℕ) : (topQ r q).LawOfAggregateDemand := by
  intro S T hST
  rw [card_topQ hr, card_topQ hr]
  have := length_filter_le_of_imp
    (P := fun x => decide (x ∈ S)) (Q := fun x => decide (x ∈ T))
    (fun a ha => by simp only [decide_eq_true_eq] at ha ⊢; exact hST ha) r
  omega

theorem topQ_irc {r : List X} (hr : r.Nodup) (q : ℕ) : (topQ r q).IRC :=
  irc_of_substitutes_of_lad (topQ_substitutes r q) (topQ_lad hr q)

theorem topQ_zero (r : List X) (S : Finset X) : (topQ r 0).choose S = ∅ := by
  simp [topQ]

end ChoiceFn

/-! ### Markets without IRC -/

/-- A market whose hospital choice functions are arbitrary contractive choice functions on
menus, with no IRC or feasibility assumed. -/
structure PreMarket (D H X : Type*) [DecidableEq X] where
  /-- The doctor named in a contract. -/
  doctor : X → D
  /-- The hospital named in a contract. -/
  hospital : X → H
  /-- Doctor `d`'s acceptable contracts, best first. -/
  dpref : D → List X
  dpref_doctor : ∀ d, ∀ x ∈ dpref d, doctor x = d
  /-- Hospital `h`'s choice from a menu. -/
  choose : H → Finset X → Finset X
  choose_subset : ∀ h S, choose h S ⊆ S

namespace PreMarket

variable {D H X : Type*} [DecidableEq X] (m : PreMarket D H X)

/-- Doctor `d`'s choice from `S`. -/
def doctorChoice (d : D) (S : Finset X) : Option X :=
  (m.dpref d).find? fun x => decide (x ∈ S)

/-- The doctors' aggregate choice. -/
def chooseD (S : Finset X) : Finset X :=
  S.filter fun x => m.doctorChoice (m.doctor x) S = some x

/-- Contracts rejected by their doctors. -/
def rejectD (S : Finset X) : Finset X := S \ m.chooseD S

/-- The hospitals' aggregate choice. -/
def chooseH (S : Finset X) : Finset X :=
  S.filter fun x => x ∈ m.choose (m.hospital x) S

/-- Contracts rejected by their hospitals. -/
def rejectH (S : Finset X) : Finset X := S \ m.chooseH S

/-- Stability, with the same definition as `Market.IsStable`. -/
def IsStable (Y : Finset X) : Prop :=
  m.chooseD Y = Y ∧ m.chooseH Y = Y ∧
    ∀ h Z, Z = m.choose h (Y ∪ Z) → Z ⊆ m.chooseD (Y ∪ Z) → Z = m.choose h Y

variable [Fintype X]

/-- The operator of `Market.step`. -/
def step (p : Finset X × (Finset X)ᵒᵈ) : Finset X × (Finset X)ᵒᵈ :=
  (univ \ m.rejectH (ofDual p.2), toDual (univ \ m.rejectD p.1))

instance decidableIsStable [Fintype H] (Y : Finset X) : Decidable (m.IsStable Y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ _, _))

end PreMarket

namespace Market

variable {D H X : Type*} [DecidableEq X] (m : Market D H X)

/-- Forget feasibility and IRC. -/
def toPreMarket : PreMarket D H X where
  doctor := m.doctor
  hospital := m.hospital
  dpref := m.dpref
  dpref_doctor := m.dpref_doctor
  choose := m.choose
  choose_subset := m.choose_subset

/-- Hospital `h`'s choice as an abstract choice function. -/
def hospitalChoiceFn (h : H) : ChoiceFn X where
  choose := m.choose h
  choose_subset := m.choose_subset h

theorem substitutes_iff_hospitalChoiceFn :
    m.Substitutes ↔ ∀ h, (m.hospitalChoiceFn h).Substitutes := Iff.rfl

theorem lad_iff_hospitalChoiceFn :
    m.LawOfAggregateDemand ↔ ∀ h, (m.hospitalChoiceFn h).LawOfAggregateDemand := Iff.rfl

theorem hospitalChoiceFn_irc (h : H) : (m.hospitalChoiceFn h).IRC := m.choose_irc h

theorem toPreMarket_isStable {Y : Finset X} : m.toPreMarket.IsStable Y ↔ m.IsStable Y :=
  Iff.rfl

theorem toPreMarket_step [Fintype X] : m.toPreMarket.step = m.step := rfl

/-- Hospital `h` and the doctors named in `Z` block `Y`: `h` chooses exactly `Z` from `Y ∪ Z`,
every contract of `Z` is chosen by its doctor from `Y ∪ Z`, and `Z` differs from `h`'s choice
from `Y`. -/
def Blocks (Y : Finset X) (h : H) (Z : Finset X) : Prop :=
  Z ≠ m.choose h Y ∧ Z = m.choose h (Y ∪ Z) ∧ Z ⊆ m.chooseD (Y ∪ Z)

/-- Individual rationality: both sides choose all of `Y` from `Y`. -/
def IsIndividuallyRational (Y : Finset X) : Prop := m.chooseD Y = Y ∧ m.chooseH Y = Y

variable {m} in
theorem isStable_iff_not_blocks {Y : Finset X} :
    m.IsStable Y ↔ m.IsIndividuallyRational Y ∧ ∀ h Z, ¬ m.Blocks Y h Z := by
  unfold IsStable IsIndividuallyRational Blocks
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun h Z ⟨hne, hZ, hZD⟩ => hne (h3 h Z hZ hZD)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun h Z hZ hZD => by_contra fun hne => h3 h Z ⟨hne, hZ, hZD⟩⟩

instance decidableBlocks (Y : Finset X) (h : H) (Z : Finset X) : Decidable (m.Blocks Y h Z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableIsIndividuallyRational (Y : Finset X) :
    Decidable (m.IsIndividuallyRational Y) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Market

end MathlibExt.GameTheory.Matching.Contracts
