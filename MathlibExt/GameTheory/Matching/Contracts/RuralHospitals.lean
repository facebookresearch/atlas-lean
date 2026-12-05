/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Stability
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Matching with contracts: the rural hospitals theorem

Hatfield and Milgrom, *Matching with Contracts*, AER 95 (2005), §III.A, Theorem 8, for the
markets of `MathlibExt.GameTheory.Matching.Contracts.Basic`: if hospitals' choices are substitutes
and satisfy the law of aggregate demand, then any two stable sets of contracts

* match the same doctors (`image_doctor_eq_of_isStable`, `doctorChoice_isSome_iff_of_isStable`;
  each doctor signs the same number of contracts, `card_filter_doctor_eq_of_isStable`), and
* give every hospital the same number of contracts (`card_choose_eq_of_isStable`).

The proof is the published one. Every doctor weakly prefers the doctor-optimal stable set
`doctorOptimal` to a stable set `Z` and every hospital weakly prefers `Z` to it
(`doctorOptimal_spec`). The first fact shows the doctors matched at `Z` are matched at
`doctorOptimal`, so `|Z| ≤ |doctorOptimal|`. By the law of aggregate demand and the second fact
each hospital signs at least as many contracts at `Z` as at `doctorOptimal`; summing over hospitals
gives `|doctorOptimal| ≤ |Z|`, so all these inequalities are equalities.

Without aggregate demand the counts can differ (Hatfield and Milgrom, p. 924, before Theorem 8).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset

namespace Market

variable {D H X : Type*} [DecidableEq X] {m : Market D H X}

/-- An allocation signs one contract per matched doctor. -/
theorem IsAllocation.card_image_doctor [DecidableEq D] {Y : Finset X} (hY : m.IsAllocation Y) :
    (Y.image m.doctor).card = Y.card :=
  card_image_of_injOn fun x hx y hy h => hY x hx y hy h

/-- At a stable set a doctor is matched exactly when it chooses a contract from the set. -/
theorem IsStable.doctorChoice_isSome_iff [DecidableEq D] {Y : Finset X} (hY : m.IsStable Y)
    {d : D} : (m.doctorChoice d Y).isSome ↔ d ∈ Y.image m.doctor := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact mem_image.2 ⟨x, doctorChoice_mem hx, doctor_of_doctorChoice hx⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    rw [hY.doctorChoice_eq hx]
    rfl

/-- For stable `Y` and any finite set `T` containing every hospital named in `Y`, `Y.card` equals
the sum over `h ∈ T` of the number of contracts hospital `h` chooses from `Y`. -/
theorem IsStable.card_eq_sum {Y : Finset X} (hY : m.IsStable Y) {T : Finset H}
    (hT : ∀ x ∈ Y, m.hospital x ∈ T) : Y.card = ∑ h ∈ T, (m.choose h Y).card := by
  classical
  rw [card_eq_sum_card_fiberwise hT]
  exact sum_congr rfl fun h _ => by rw [hY.choose_eq h]

variable [Fintype X]

/-- Doctors matched at a stable set are matched at the doctor-optimal stable set. -/
theorem image_doctor_subset_doctorOptimal [DecidableEq D] (hs : m.Substitutes) {Z : Finset X}
    (hZ : m.IsStable Z) : Z.image m.doctor ⊆ m.doctorOptimal.image m.doctor := by
  intro d hd
  have hZd := (hZ.doctorChoice_isSome_iff (d := d)).2 hd
  rw [← (isStable_doctorOptimal hs).doctorChoice_isSome_iff, ← (doctorOptimal_spec hs hZ).1 d]
  cases hc : m.doctorChoice d (m.doctorOptimal ∪ Z) with
  | none => rw [doctorChoice_eq_none_of_subset subset_union_right hc] at hZd; simp at hZd
  | some _ => rfl

/-- Under the law of aggregate demand, every hospital signs at least as many contracts at a
stable set as at the doctor-optimal stable set. -/
theorem card_choose_doctorOptimal_le (hs : m.Substitutes) (hl : m.LawOfAggregateDemand)
    {Z : Finset X} (hZ : m.IsStable Z) (h : H) :
    (m.choose h m.doctorOptimal).card ≤ (m.choose h Z).card := by
  rw [← (doctorOptimal_spec hs hZ).2 h]
  exact hl h _ _ subset_union_left

/-- Rural hospitals, relative to the doctor-optimal stable set: a stable set matches the same
doctors and gives each hospital the same number of contracts. -/
theorem ruralHospitals_doctorOptimal [DecidableEq D] (hs : m.Substitutes)
    (hl : m.LawOfAggregateDemand) {Z : Finset X} (hZ : m.IsStable Z) :
    Z.image m.doctor = m.doctorOptimal.image m.doctor ∧
      ∀ h, (m.choose h Z).card = (m.choose h m.doctorOptimal).card := by
  classical
  have hY := isStable_doctorOptimal hs
  have hsub := image_doctor_subset_doctorOptimal hs hZ
  have hle := card_choose_doctorOptimal_le hs hl hZ
  have hcardZ : Z.card ≤ m.doctorOptimal.card := by
    rw [← hZ.isAllocation.card_image_doctor, ← hY.isAllocation.card_image_doctor]
    exact card_le_card hsub
  set T := (m.doctorOptimal ∪ Z).image m.hospital
  have hTY : ∀ x ∈ m.doctorOptimal, m.hospital x ∈ T :=
    fun x hx => mem_image_of_mem _ (mem_union_left _ hx)
  have hTZ : ∀ x ∈ Z, m.hospital x ∈ T := fun x hx => mem_image_of_mem _ (mem_union_right _ hx)
  have heach : ∀ h, (m.choose h Z).card = (m.choose h m.doctorOptimal).card := by
    intro h
    by_contra hne
    have hlt : (m.choose h m.doctorOptimal).card < (m.choose h Z).card :=
      lt_of_le_of_ne (hle h) (Ne.symm hne)
    have hhT : h ∈ T := by
      obtain ⟨x, hx⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
      rw [← m.hospital_of_mem_choose h Z x hx]
      exact hTZ x (m.choose_subset h Z hx)
    have := sum_lt_sum (fun h _ => hle h) ⟨h, hhT, hlt⟩
    rw [← hY.card_eq_sum hTY, ← hZ.card_eq_sum hTZ] at this
    omega
  refine ⟨eq_of_subset_of_card_le hsub ?_, heach⟩
  rw [hZ.isAllocation.card_image_doctor, hY.isAllocation.card_image_doctor,
    hY.card_eq_sum hTY, hZ.card_eq_sum hTZ]
  exact (sum_congr rfl fun h _ => heach h).ge

omit [Fintype X] in
/-- **Hatfield–Milgrom Theorem 8** (rural hospitals), doctors: two stable sets match the same
doctors. -/
theorem image_doctor_eq_of_isStable [DecidableEq D] [Finite X] (hs : m.Substitutes)
    (hl : m.LawOfAggregateDemand) {Y Z : Finset X} (hY : m.IsStable Y) (hZ : m.IsStable Z) :
    Y.image m.doctor = Z.image m.doctor :=
  have := Fintype.ofFinite X
  (ruralHospitals_doctorOptimal hs hl hY).1.trans (ruralHospitals_doctorOptimal hs hl hZ).1.symm

omit [Fintype X] in
/-- **Hatfield–Milgrom Theorem 8**, matched status: a doctor is matched at one stable set exactly
when it is matched at another. -/
theorem doctorChoice_isSome_iff_of_isStable [Finite X] (hs : m.Substitutes)
    (hl : m.LawOfAggregateDemand)
    {Y Z : Finset X} (hY : m.IsStable Y) (hZ : m.IsStable Z) (d : D) :
    (m.doctorChoice d Y).isSome ↔ (m.doctorChoice d Z).isSome := by
  classical
  rw [hY.doctorChoice_isSome_iff, hZ.doctorChoice_isSome_iff,
    image_doctor_eq_of_isStable hs hl hY hZ]

omit [Fintype X] in
/-- **Hatfield–Milgrom Theorem 8**, as stated for doctors: every doctor signs the same number of
contracts (zero or one) at any two stable sets. -/
theorem card_filter_doctor_eq_of_isStable [DecidableEq D] [Finite X] (hs : m.Substitutes)
    (hl : m.LawOfAggregateDemand) {Y Z : Finset X} (hY : m.IsStable Y) (hZ : m.IsStable Z)
    (d : D) :
    (Y.filter fun x => m.doctor x = d).card = (Z.filter fun x => m.doctor x = d).card := by
  have key : ∀ {W : Finset X}, m.IsStable W →
      (W.filter fun x => m.doctor x = d).card = if d ∈ W.image m.doctor then 1 else 0 := by
    intro W hW
    split_ifs with hd
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
      rw [card_eq_one]
      refine ⟨x, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hx, rfl⟩, fun y hy => ?_⟩⟩
      exact hW.isAllocation y (mem_filter.1 hy).1 x hx (mem_filter.1 hy).2
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun x hx hxd => hd (mem_image.2 ⟨x, hx, hxd⟩)
  rw [key hY, key hZ, image_doctor_eq_of_isStable hs hl hY hZ]

omit [Fintype X] in
/-- **Hatfield–Milgrom Theorem 8**, hospitals: every hospital signs the same number of contracts
at any two stable sets. -/
theorem card_choose_eq_of_isStable [Finite X] (hs : m.Substitutes)
    (hl : m.LawOfAggregateDemand)
    {Y Z : Finset X} (hY : m.IsStable Y) (hZ : m.IsStable Z) (h : H) :
    (m.choose h Y).card = (m.choose h Z).card := by
  classical
  have := Fintype.ofFinite X
  exact ((ruralHospitals_doctorOptimal hs hl hY).2 h).trans
    ((ruralHospitals_doctorOptimal hs hl hZ).2 h).symm

omit [Fintype X] in
/-- Two stable sets have the same number of contracts. -/
theorem card_eq_of_isStable [Finite X] (hs : m.Substitutes)
    (hl : m.LawOfAggregateDemand)
    {Y Z : Finset X} (hY : m.IsStable Y) (hZ : m.IsStable Z) : Y.card = Z.card := by
  classical
  rw [← hY.isAllocation.card_image_doctor, ← hZ.isAllocation.card_image_doctor,
    image_doctor_eq_of_isStable hs hl hY hZ]

end Market

end MathlibExt.GameTheory.Matching.Contracts
