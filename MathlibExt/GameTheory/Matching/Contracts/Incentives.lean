/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.RuralHospitals

/-! # Matching with contracts: truthful reporting by doctors

Hatfield and Milgrom, *Matching with Contracts*, AER 95 (2005), §III.B, Theorems 10 and 11, for
the doctor-optimal stable set `doctorOptimal` (the doctor-offering algorithm) of the markets of
`MathlibExt.GameTheory.Matching.Contracts.Basic`.

Doctor `d` reports an arbitrary list `l` of its own contracts (`withPref`); the hospitals' choices
and the other doctors' lists stay fixed. Doctor `d` *obtains* `x` under the report if `x` is a
contract of `d` in the doctor-optimal stable set of the resulting market.

* Theorem 10 (`mem_doctorOptimal_withPref_singleton`): with substitutes, if `d` obtains `x` by
  some report, then `d` obtains `x` by reporting `[x]` alone. The doctor-optimal set of the
  first report stays stable after the change, and the doctor-optimal set of `[x]` gives every
  doctor at least as much.
* Theorem 11 (`exists_idxOf_le_of_mem_doctorOptimal_withPref`, `doctorChoice_doctorOptimal_union`):
  Suppose hospitals satisfy substitutes and aggregate demand, and a report gives `d` a contract `x`
  on its true list. Truthful reporting then gives `d` a contract it ranks weakly above `x`.
  To see why, truncate the true list at `x`. If the truncated outcome left `d` unmatched, it would
  be stable for the singleton report `[x]`, contrary to Theorems 8 and 10. Thus `d` gets a contract
  weakly above `x` at the truncated report. This outcome is stable for the true report, so the
  truthful doctor-optimal outcome is weakly better for `d`.

Under those hypotheses, let `Y` and `Y'` be the doctor-optimal outcomes for the true and reported
lists. From `Y ∪ Y'` the doctor makes the same true choice as from `Y`, which can be `none`.
This comparison does not require the contract obtained by the report to be truly acceptable.
The rank version uses `List.idxOf` on the true list, with smaller rank better.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset

/-! ### First available element and rank in a list -/

section ListRank

variable {α : Type*} [DecidableEq α]

/-- The first element satisfying `p` has rank at most that of any element satisfying `p`. -/
theorem idxOf_le_of_find?_eq_some {p : α → Bool} :
    ∀ {l : List α} {w z : α}, l.find? p = some w → z ∈ l → p z = true →
      l.idxOf w ≤ l.idxOf z
  | [], _, _, h, _, _ => by simp at h
  | a :: l, w, z, h, hz, hpz => by
    by_cases hpa : p a = true
    · rw [List.find?_cons_of_pos hpa] at h
      obtain rfl := Option.some.inj h
      simp [List.idxOf_cons_self]
    · rw [List.find?_cons_of_neg hpa] at h
      have hwa : a ≠ w := fun e => hpa (e ▸ List.find?_some h)
      have hza : a ≠ z := fun e => hpa (e ▸ hpz)
      rw [List.idxOf_cons_ne _ hwa, List.idxOf_cons_ne _ hza]
      exact Nat.succ_le_succ
        (idxOf_le_of_find?_eq_some h ((List.mem_cons.1 hz).resolve_left hza.symm) hpz)

/-- `find?` returns the element of least rank satisfying the predicate. -/
theorem find?_eq_some_iff_idxOf {p : α → Bool} {l : List α} {w : α} :
    l.find? p = some w ↔ w ∈ l ∧ p w = true ∧ ∀ z ∈ l, p z = true → l.idxOf w ≤ l.idxOf z := by
  refine ⟨fun h => ⟨List.mem_of_find?_eq_some h, List.find?_some h,
    fun z hz hpz => idxOf_le_of_find?_eq_some h hz hpz⟩, fun ⟨hw, hpw, hmin⟩ => ?_⟩
  cases h : l.find? p with
  | none => exact absurd hpw (List.find?_eq_none.1 h w hw)
  | some v =>
    have hv := List.mem_of_find?_eq_some h
    have := idxOf_le_of_find?_eq_some h hw hpw
    have := hmin v hv (List.find?_some h)
    exact congrArg some ((List.idxOf_inj hv).1 (by omega))

end ListRank

namespace Market

variable {D H X : Type*} [DecidableEq X] [DecidableEq D] (m : Market D H X)

/-! ### Changing one doctor's report -/

/-- The market in which doctor `d` reports the list `l` of its own contracts, best first.
Reducible, so that its doctors and hospitals are syntactically those of `m` to unification. -/
abbrev withPref (d : D) (l : List X) (hl : ∀ x ∈ l, m.doctor x = d) : Market D H X where
  doctor := m.doctor
  hospital := m.hospital
  dpref := Function.update m.dpref d l
  dpref_doctor d' x hx := by
    by_cases h : d' = d
    · subst h
      rw [Function.update_self] at hx
      exact hl x hx
    · rw [Function.update_of_ne h] at hx
      exact m.dpref_doctor d' x hx
  choose := m.choose
  choose_subset := m.choose_subset
  hospital_of_mem_choose := m.hospital_of_mem_choose
  doctor_injOn_choose := m.doctor_injOn_choose
  choose_irc := m.choose_irc

variable {m}

@[simp] theorem withPref_doctor {d : D} {l : List X} {hl} : (m.withPref d l hl).doctor = m.doctor :=
  rfl

@[simp] theorem withPref_choose {d : D} {l : List X} {hl} : (m.withPref d l hl).choose = m.choose :=
  rfl

theorem substitutes_withPref {d : D} {l : List X} {hl} :
    (m.withPref d l hl).Substitutes ↔ m.Substitutes :=
  Iff.rfl

theorem lawOfAggregateDemand_withPref {d : D} {l : List X} {hl} :
    (m.withPref d l hl).LawOfAggregateDemand ↔ m.LawOfAggregateDemand :=
  Iff.rfl

theorem withPref_withPref {d : D} {l l' : List X} {hl hl'} :
    (m.withPref d l hl).withPref d l' hl' = m.withPref d l' hl' := by
  simp only [withPref, Function.update_idem]

/-- Reporting the true list changes nothing. -/
theorem withPref_dpref {d : D} {hl} : m.withPref d (m.dpref d) hl = m := by
  simp only [withPref, Function.update_eq_self]

theorem doctorChoice_withPref_self {d : D} {l : List X} {hl} {S : Finset X} :
    (m.withPref d l hl).doctorChoice d S = l.find? fun x => decide (x ∈ S) := by
  simp [doctorChoice]

theorem doctorChoice_withPref_of_ne {d d' : D} {l : List X} {hl} (h : d' ≠ d) {S : Finset X} :
    (m.withPref d l hl).doctorChoice d' S = m.doctorChoice d' S := by
  simp [doctorChoice, Function.update_of_ne h]

/-- Stability survives a change of `d`'s list if `d` makes the same choice from the stable set and
every contract `d` would now choose alongside a hospital's choice was also chosen before. -/
theorem IsStable.withPref {Y : Finset X} (hY : m.IsStable Y) {d : D} {l : List X} {hl}
    (hIR : (m.withPref d l hl).doctorChoice d Y = m.doctorChoice d Y)
    (hblock : ∀ h Z, Z = m.choose h (Y ∪ Z) → ∀ z ∈ Z, m.doctor z = d →
      (m.withPref d l hl).doctorChoice d (Y ∪ Z) = some z → m.doctorChoice d (Y ∪ Z) = some z) :
    (m.withPref d l hl).IsStable Y := by
  have hc : ∀ d', (m.withPref d l hl).doctorChoice d' Y = m.doctorChoice d' Y := by
    intro d'
    by_cases h : d' = d
    · subst h; exact hIR
    · exact doctorChoice_withPref_of_ne h
  refine ⟨?_, hY.2.1, fun h Z hZ hZD => hY.2.2 h Z hZ fun z hz => ?_⟩
  · ext x
    rw [mem_chooseD, hc, withPref_doctor, ← mem_chooseD, hY.1]
  · have hzc := mem_chooseD.1 (hZD hz)
    rw [mem_chooseD]
    by_cases hd : m.doctor z = d
    · rw [hd] at hzc ⊢
      exact hblock h Z hZ z hz hd hzc
    · rwa [doctorChoice_withPref_of_ne hd] at hzc

omit [DecidableEq D] in
/-- At a stable set, a doctor's choice is its contract in the set. -/
theorem IsStable.doctorChoice_eq_some_iff {Y : Finset X} (hY : m.IsStable Y) {d : D} {x : X} :
    m.doctorChoice d Y = some x ↔ x ∈ Y ∧ m.doctor x = d := by
  refine ⟨fun h => ⟨doctorChoice_mem h, doctor_of_doctorChoice h⟩, ?_⟩
  rintro ⟨hx, rfl⟩
  exact hY.doctorChoice_eq hx

/-- A doctor holding `x` in a stable set keeps it stable by reporting `[x]` alone. -/
theorem IsStable.withPref_singleton {Y : Finset X} (hY : m.IsStable Y) {x : X} (hxY : x ∈ Y)
    {d : D} (hxd : m.doctor x = d) {hl} : (m.withPref d [x] hl).IsStable Y := by
  have hdY : m.doctorChoice d Y = some x := hxd ▸ hY.doctorChoice_eq hxY
  refine hY.withPref ?_ fun h Z hZ z hz hzd hzc => ?_
  · rw [doctorChoice_withPref_self, hdY]
    simp [hxY]
  · rw [doctorChoice_withPref_self] at hzc
    have hzx : z = x := List.mem_singleton.1 (List.mem_of_find?_eq_some hzc)
    subst hzx
    rw [← hdY]
    apply doctorChoice_congr
    intro y hy
    refine ⟨fun h' => (mem_union.1 h').elim id fun hyZ => ?_, fun h' => mem_union_left _ h'⟩
    rw [hZ] at hyZ hz
    rw [m.doctor_injOn_choose h _ y hyZ z hz ((m.dpref_doctor d y hy).trans hzd.symm)]
    exact hxY

/-- An unmatched doctor keeps a stable set stable by reporting a single acceptable contract. -/
theorem IsStable.withPref_singleton_of_unmatched {Y : Finset X} (hY : m.IsStable Y) {d : D}
    (hdY : m.doctorChoice d Y = none) {x : X} (hx : x ∈ m.dpref d) {hl} :
    (m.withPref d [x] hl).IsStable Y := by
  have hxY : x ∉ Y := fun h => (doctorChoice_eq_none_iff.1 hdY) x hx h
  refine hY.withPref ?_ fun h Z hZ z hz hzd hzc => ?_
  · rw [doctorChoice_withPref_self, hdY]
    simp [hxY]
  · rw [doctorChoice_withPref_self] at hzc
    have hzx : z = x := List.mem_singleton.1 (List.mem_of_find?_eq_some hzc)
    subst hzx
    have hsingle : m.doctorChoice d {z} = some z :=
      find?_eq_some_iff_idxOf.2 ⟨hx, by simp, fun w _ hw => by
        simp only [decide_eq_true_eq, mem_singleton] at hw
        rw [hw]⟩
    rw [← hsingle]
    apply doctorChoice_congr
    intro y hy
    simp only [mem_union, mem_singleton]
    constructor
    · rintro (hyY | hyZ)
      · exact absurd hyY fun h' => (doctorChoice_eq_none_iff.1 hdY) y hy h'
      · rw [hZ] at hyZ hz
        exact m.doctor_injOn_choose h _ y hyZ z hz ((m.dpref_doctor d y hy).trans hzd.symm)
    · rintro rfl
      exact Or.inr hz

/-! ### Theorem 10: a single contract is as good as any report -/

omit [DecidableEq D] in
/-- The report `[x]` names only `x`'s doctor. -/
theorem singleton_doctor {d : D} {x : X} (hxd : m.doctor x = d) : ∀ y ∈ [x], m.doctor y = d :=
  fun _ hy => List.mem_singleton.1 hy ▸ hxd

variable [Fintype X]

/-- **Hatfield–Milgrom Theorem 10**: with substitutes, if doctor `d` obtains `x` in the
doctor-optimal stable set by reporting some list `l`, then `d` also obtains `x` by reporting `[x]`
as its only acceptable contract. -/
theorem mem_doctorOptimal_withPref_singleton (hs : m.Substitutes) {d : D} {l : List X} {hl}
    {x : X} (hx : x ∈ (m.withPref d l hl).doctorOptimal) (hxd : m.doctor x = d) :
    x ∈ (m.withPref d [x] (singleton_doctor hxd)).doctorOptimal := by
  set hx' := singleton_doctor hxd
  have hY' := isStable_doctorOptimal (m := m.withPref d l hl) hs
  have hQ : (m.withPref d [x] hx').IsStable (m.withPref d l hl).doctorOptimal := by
    have := hY'.withPref_singleton hx hxd (hl := hx')
    rwa [withPref_withPref] at this
  have h := (doctorOptimal_spec (m := m.withPref d [x] hx') hs hQ).1 d
  rw [doctorChoice_withPref_self, doctorChoice_withPref_self] at h
  have : ([x].find? fun y => decide (y ∈ (m.withPref d [x] hx').doctorOptimal ∪
      (m.withPref d l hl).doctorOptimal)) = some x := by simp [hx]
  rw [this] at h
  simpa using List.find?_some h.symm

/-! ### Theorem 11: truthful reporting -/

/-- Keep entries whose first position on `d`'s list is at most that of `x`, retaining repetitions.
On a list without repeats this is the prefix through `x` if present, or the full list otherwise. -/
def truncate (d : D) (x : X) : List X :=
  (m.dpref d).filter fun y => decide ((m.dpref d).idxOf y ≤ (m.dpref d).idxOf x)

omit [Fintype X] [DecidableEq D] in
theorem truncate_doctor {d : D} {x : X} : ∀ y ∈ m.truncate d x, m.doctor y = d :=
  fun y hy => m.dpref_doctor d y (List.mem_filter.1 hy).1

omit [Fintype X] in
/-- Choice from the truncated list, read in the true list. -/
theorem doctorChoice_truncate {d : D} {x : X} {S : Finset X} {w : X}
    (h : (m.withPref d (m.truncate d x) truncate_doctor).doctorChoice d S = some w) :
    m.doctorChoice d S = some w ∧ (m.dpref d).idxOf w ≤ (m.dpref d).idxOf x := by
  rw [doctorChoice_withPref_self, truncate, List.find?_filter, find?_eq_some_iff_idxOf] at h
  obtain ⟨hw, hpw, hmin⟩ := h
  simp only [decide_eq_true_eq] at hpw hmin
  refine ⟨find?_eq_some_iff_idxOf.2 ⟨hw, by simpa using hpw.2, fun z hz hzS => ?_⟩, hpw.1⟩
  by_cases hzx : (m.dpref d).idxOf z ≤ (m.dpref d).idxOf x
  · exact hmin z hz (by simpa [hzx] using hzS)
  · omega

omit [Fintype X] in
/-- If `d` holds a contract `y` of the truncated list at a stable set of the truncated report,
the set is stable for the true report. -/
theorem IsStable.of_truncate {d : D} {x : X} {Y : Finset X}
    (hY : (m.withPref d (m.truncate d x) truncate_doctor).IsStable Y) {y : X}
    (hy : (m.withPref d (m.truncate d x) truncate_doctor).doctorChoice d Y = some y) :
    m.IsStable Y := by
  have h := hY.withPref (l := m.dpref d) (hl := fun z hz => m.dpref_doctor d z hz) ?_ ?_
  · rwa [withPref_withPref, withPref_dpref] at h
  · rw [hy, doctorChoice_withPref_self]
    exact (doctorChoice_truncate hy).1
  · intro h Z _ z _ _ hzc
    rw [doctorChoice_withPref_self] at hzc
    cases hc : (m.withPref d (m.truncate d x) truncate_doctor).doctorChoice d (Y ∪ Z) with
    | none =>
      exact absurd (doctorChoice_eq_none_of_subset subset_union_left hc) (by rw [hy]; simp)
    | some w =>
      have hw := (doctorChoice_truncate hc).1
      change m.doctorChoice d (Y ∪ Z) = some z at hzc
      rw [hzc] at hw
      exact hw.symm

/-- **Hatfield–Milgrom Theorem 11**, in the true ranking: with substitutes and the law of
aggregate demand, if doctor `d` obtains `x` in the doctor-optimal stable set by reporting any list
`l`, and `x` is acceptable in `d`'s true list, then truthful reporting gives `d` a contract `w`
ranked weakly above `x` in that list. -/
theorem exists_idxOf_le_of_mem_doctorOptimal_withPref (hs : m.Substitutes)
    (hlad : m.LawOfAggregateDemand) {d : D} {l : List X} {hl} {x : X}
    (hx : x ∈ (m.withPref d l hl).doctorOptimal) (hxd : m.doctor x = d) (hxP : x ∈ m.dpref d) :
    ∃ w ∈ m.doctorOptimal, m.doctor w = d ∧ (m.dpref d).idxOf w ≤ (m.dpref d).idxOf x := by
  set T := m.truncate d x
  set Mt := m.withPref d T truncate_doctor
  have h1 := singleton_doctor hxd
  have hxT : x ∈ Mt.dpref d := by
    rw [show Mt.dpref d = T from Function.update_self ..]
    exact List.mem_filter.2 ⟨hxP, by simp⟩
  have hYt := isStable_doctorOptimal (m := Mt) hs
  -- `d` obtains `x` by reporting `[x]` (Theorem 10).
  have hxQ := mem_doctorOptimal_withPref_singleton hs hx hxd
  -- `d` is matched at the doctor-optimal set of the truncated report.
  obtain ⟨y, hy⟩ : ∃ y, Mt.doctorChoice d Mt.doctorOptimal = some y := by
    cases hc : Mt.doctorChoice d Mt.doctorOptimal with
    | some y => exact ⟨y, rfl⟩
    | none =>
      have hQt := hYt.withPref_singleton_of_unmatched hc hxT (hl := h1)
      rw [withPref_withPref] at hQt
      have hiff := doctorChoice_isSome_iff_of_isStable (m := m.withPref d [x] h1) hs hlad
        (isStable_doctorOptimal hs) hQt d
      rw [doctorChoice_withPref_self, doctorChoice_withPref_self] at hiff
      have hxt : x ∉ Mt.doctorOptimal := (doctorChoice_eq_none_iff.1 hc) x hxT
      simp [hxQ, hxt] at hiff
  obtain ⟨hyP, hyx⟩ := doctorChoice_truncate hy
  -- That set is stable for the truthful report; compare with the truthful doctor-optimal set.
  have hYm := hYt.of_truncate hy
  have hspec := (doctorOptimal_spec hs hYm).1 d
  cases hc : m.doctorChoice d (m.doctorOptimal ∪ Mt.doctorOptimal) with
  | none =>
    exact absurd (doctorChoice_eq_none_of_subset subset_union_right hc) (by rw [hyP]; simp)
  | some w =>
    rw [hc] at hspec
    obtain ⟨hwP, -, hmin⟩ := find?_eq_some_iff_idxOf.1 hc
    have hyU : y ∈ m.doctorOptimal ∪ Mt.doctorOptimal :=
      mem_union_right _ (doctorChoice_mem hy)
    refine ⟨w, doctorChoice_mem hspec.symm, doctor_of_doctorChoice hspec.symm, ?_⟩
    have := hmin y (doctorChoice_mem_dpref hyP) (by simpa using hyU)
    omega

/-- **Hatfield–Milgrom Theorem 11**, by revealed choice: with substitutes and the law of aggregate
demand, for every report `l` of doctor `d`, `d`'s true choice from the truthful and the
manipulated doctor-optimal stable sets together is its truthful outcome. Truthful reporting is a
dominant strategy for doctors. -/
theorem doctorChoice_doctorOptimal_union (hs : m.Substitutes) (hlad : m.LawOfAggregateDemand)
    (d : D) (l : List X) (hl : ∀ x ∈ l, m.doctor x = d) :
    m.doctorChoice d (m.doctorOptimal ∪ (m.withPref d l hl).doctorOptimal) =
      m.doctorChoice d m.doctorOptimal := by
  have hY' := isStable_doctorOptimal (m := m.withPref d l hl) hs
  by_cases hx : ∃ x ∈ (m.withPref d l hl).doctorOptimal, m.doctor x = d ∧ x ∈ m.dpref d
  · obtain ⟨x, hx, hxd, hxP⟩ := hx
    obtain ⟨w, hw, hwd, hle⟩ := exists_idxOf_le_of_mem_doctorOptimal_withPref hs hlad hx hxd hxP
    have hY := isStable_doctorOptimal (m := m) hs
    have hwc : m.doctorChoice d m.doctorOptimal = some w := hY.doctorChoice_eq_some_iff.2 ⟨hw, hwd⟩
    rw [hwc]
    obtain ⟨hwP, -, hmin⟩ := find?_eq_some_iff_idxOf.1 hwc
    refine find?_eq_some_iff_idxOf.2 ⟨hwP, by simp [hw], fun z hz hzU => ?_⟩
    simp only [decide_eq_true_eq, mem_union] at hzU
    rcases hzU with hzY | hzY'
    · exact hmin z hz (by simpa using hzY)
    · have hzd := m.dpref_doctor d z hz
      rw [hY'.isAllocation z hzY' x hx (hzd.trans hxd.symm)]
      exact hle
  · push Not at hx
    apply doctorChoice_congr
    intro y hy
    refine ⟨fun h => (mem_union.1 h).elim id fun hyY' => ?_, fun h => mem_union_left _ h⟩
    exact absurd hy (hx y hyY' (m.dpref_doctor d y hy))

end Market

end MathlibExt.GameTheory.Matching.Contracts
