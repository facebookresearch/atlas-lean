/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Stability

/-! # Matching with contracts: abstract choice functions

`ChoiceFn X` chooses only offered contracts. Substitutes, irrelevance of rejected contracts (IRC)
and the law of aggregate demand are separate properties, not assumptions built into the type.

* Substitutes is equivalent to monotone rejection (`substitutes_iff_reject_mono`). Substitutes
  and aggregate demand imply IRC (`irc_of_substitutes_of_lad`).
* `ofRanked` chooses from a ranking of bundles and satisfies IRC. The ranking of bundles need not
  agree with any ranking of individual contracts.
* `topQ r q` filters `r` to offered entries, takes the first `q`, then forms a set. Substitutes
  holds even with repetitions. Without repetitions, these are the best available contracts up to
  quota, and aggregate demand and IRC also hold. One contract per doctor is not enforced.
* `PreMarket` drops hospital feasibility and IRC but retains the stability predicate and the
  simultaneous menu update. `Market.Blocks` expresses a blocking bundle in a feasible market.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset OrderDual

/-- A contractive choice function: every finite menu `S` is mapped to a subset of `S`.
The type of all possible contracts need not be finite. -/
structure ChoiceFn (X : Type*) [DecidableEq X] where
  /-- The chosen subset of a menu. -/
  choose : Finset X → Finset X
  choose_subset : ∀ S, choose S ⊆ S

namespace ChoiceFn

variable {X : Type*} [DecidableEq X] (C : ChoiceFn X)

/-- The contracts in the finite menu `S` that do not belong to `C.choose S`. -/
def reject (S : Finset X) : Finset X := S \ C.choose S

/-- For finite menus `S ⊆ T`, every contract chosen from `T` that belongs to `S` is chosen from `S`.
In Hatfield and Milgrom (2005), §II, every subset of the finite contract universe is a menu. -/
def Substitutes : Prop := ∀ S T : Finset X, S ⊆ T → C.choose T ∩ S ⊆ C.choose S

/-- Irrelevance of rejected contracts: for finite menus `C(T) ⊆ S ⊆ T`, one has `C(S) = C(T)`.
Removing only rejected contracts cannot change the choice (Aygün and Sönmez, 2013, pp. 2050–51). -/
def IRC : Prop := ∀ S T : Finset X, C.choose T ⊆ S → S ⊆ T → C.choose S = C.choose T

/-- For finite menus `S ⊆ T`, `|C(S)| ≤ |C(T)|`, even if the contract type is infinite.
Hatfield and Milgrom (2005, §III, p. 923) test all nested subsets of a finite contract universe. -/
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

/-- Choose the first bundle in `L` contained in the offered menu, or `∅` if none is contained. -/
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

/-- Filter `r` to entries in `S`, take the first `q` entries, then form a set. Repeated entries
consume quota. With no repetitions this gives the best available listed contracts up to quota. -/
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

/-- Doctors list their own acceptable contracts best first. Hospital choices must be subsets of
the offered finite menu, but need not satisfy IRC, select only their own contracts, or select
at most one contract per doctor. The contract type need not be finite. -/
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

/-- The first contract on doctor `d`'s list that belongs to `S`, or `none` if none is offered. -/
def doctorChoice (d : D) (S : Finset X) : Option X :=
  (m.dpref d).find? fun x => decide (x ∈ S)

/-- Contracts `x` in `S` for which the doctor named on `x` chooses `x` from `S`. -/
def chooseD (S : Finset X) : Finset X :=
  S.filter fun x => m.doctorChoice (m.doctor x) S = some x

/-- Doctor rejections: `S` minus the aggregate doctor choice `chooseD S`. -/
def rejectD (S : Finset X) : Finset X := S \ m.chooseD S

/-- Contracts `x` in `S` selected from `S` by the hospital named on `x`. -/
def chooseH (S : Finset X) : Finset X :=
  S.filter fun x => x ∈ m.choose (m.hospital x) S

/-- Hospital rejections: `S` minus the aggregate hospital choice `chooseH S`. -/
def rejectH (S : Finset X) : Finset X := S \ m.chooseH S

/-- Both sides choose all of `Y`: `chooseD Y = Y` and `chooseH Y = Y`. No hospital `h` can
block with a finite bundle `Z` different from `choose h Y`: if `h` chooses exactly `Z` from
`Y ∪ Z`, and `Z ⊆ chooseD (Y ∪ Z)`, then `Z = choose h Y`. No IRC is assumed here. -/
def IsStable (Y : Finset X) : Prop :=
  m.chooseD Y = Y ∧ m.chooseH Y = Y ∧
    ∀ h Z, Z = m.choose h (Y ∪ Z) → Z ⊆ m.chooseD (Y ∪ Z) → Z = m.choose h Y

variable [Fintype X]

/-- Simultaneously update `(A,B)` to `(X ∖ rejectH B, X ∖ rejectD A)` in a finite contract
universe `X`. Both coordinates use the old menus; hospitals do not use the new doctor menu. -/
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
