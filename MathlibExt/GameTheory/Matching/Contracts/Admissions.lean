/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Stability
public import MathlibExt.GameTheory.Matching.ResponsiveChoice
public import MathlibExt.GameTheory.Matching.ResidentDeferredAcceptance
public import Mathlib.Data.Fintype.Prod

/-! # College admissions as matching with contracts

Responsive college admissions (Gale and Shapley 1962, §4) is the special case of Hatfield and
Milgrom, *Matching with Contracts*, AER 95 (2005), §I, with exactly one contract `(s, c)` for each
student `s` and college `c`. Students are the doctors and colleges the hospitals.

* A student can report a list of colleges, best first (`market`). For finitely many colleges,
  `prefList` represents any strict order on `Option C`: it lists exactly the colleges above `none`,
  in order. Existence here uses finiteness (`exists_represents`); uniqueness uses `Represents.eq`.
  Conversely, a list and the strict order it induces give the same doctor choices on every menu
  (`doctorChoice_market_eq`), the same stable sets and the same doctor-optimal contract set
  (`market_congr_orderOfList`). Their stored lists can differ: a report may repeat a college,
  whereas a list representing a strict order has no repetitions (`Represents.nodup`).
* A college chooses from a menu the contracts of its responsive top-`q` choice among the
  students offering it a contract (`collegeChoice`, `responsiveChoice`). It satisfies feasibility,
  IRC, substitutes and the law of aggregate demand (`substitutes`, `lawOfAggregateDemand`).
* The graph `graph a` of a feasible assignment is a faithful encoding (`graph_injective`), and
  it is stable in the contracts sense exactly when `a` is pairwise stable
  (`isStable_graph_iff`). Every stable set of contracts is such a graph
  (`isStable_iff_exists_graph`).
* The doctor-optimal stable set of the contract market is the graph of resident-proposing
  deferred acceptance (`doctorOptimal_eq_graph_residentDA`).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts.Admissions

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CollegeAdmissions

/-! ### Strict orders and their reported lists -/

section Lists

variable {α : Type*}

theorem lt_asymm' (o : StrictTotalOrder α) {a b : α} (h : o.lt a b) :
    ¬ o.lt b a := fun h' => o.irrefl a (o.trans h h')

theorem lt_of_not_lt' (o : StrictTotalOrder α) {a b : α} (hne : a ≠ b)
    (h : ¬ o.lt b a) : o.lt a b := (o.total hne).resolve_right h

/-- The list `l` reports the strict order `o` on `Option α`: it lists exactly the options `o`
ranks above `none`, best first. -/
def Represents (o : StrictTotalOrder (Option α)) (l : List α) : Prop :=
  (∀ c, c ∈ l ↔ o.lt (some c) none) ∧ l.Pairwise fun a b => o.lt (some a) (some b)

private theorem exists_insert_pairwise (o : StrictTotalOrder (Option α)) (a : α) :
    ∀ l : List α, l.Pairwise (fun a b => o.lt (some a) (some b)) → a ∉ l →
      ∃ l' : List α, (∀ x, x ∈ l' ↔ x = a ∨ x ∈ l) ∧
        l'.Pairwise fun a b => o.lt (some a) (some b)
  | [], _, _ => ⟨[a], by simp, by simp⟩
  | b :: l, hl, ha => by
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    have hbl := List.pairwise_cons.1 hl
    rcases o.total (fun h => hab (Option.some.inj h)) with h | h
    · refine ⟨a :: b :: l, fun x => by simp, List.Pairwise.cons ?_ hl⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact o.trans h (hbl.1 x hx)
    · obtain ⟨l', hmem, hp⟩ :=
        exists_insert_pairwise o a l hbl.2 (fun h' => ha (List.mem_cons_of_mem b h'))
      refine ⟨b :: l', fun x => by simp [hmem]; tauto, List.Pairwise.cons ?_ hp⟩
      intro x hx
      rcases (hmem x).1 hx with rfl | hx
      · exact h
      · exact hbl.1 x hx

theorem exists_represents [Finite α] (o : StrictTotalOrder (Option α)) :
    ∃ l, Represents o l := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ A : Finset α, ∃ l : List α, (∀ x, x ∈ l ↔ x ∈ A) ∧
      l.Pairwise fun a b => o.lt (some a) (some b) by
    obtain ⟨l, hl, hp⟩ := this (univ.filter fun c => o.lt (some c) none)
    exact ⟨l, fun c => by simpa using hl c, hp⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp, List.Pairwise.nil⟩
  | insert a A haA ih =>
    obtain ⟨l, hl, hp⟩ := ih
    obtain ⟨l', hl', hp'⟩ := exists_insert_pairwise o a l hp (fun h => haA ((hl a).1 h))
    exact ⟨l', fun x => by rw [hl', hl, mem_insert], hp'⟩

/-- A strict order's report: its acceptable options, best first. -/
noncomputable def prefList [Finite α] (o : StrictTotalOrder (Option α)) : List α :=
  (exists_represents o).choose

theorem represents_prefList [Finite α] (o : StrictTotalOrder (Option α)) :
    Represents o (prefList o) :=
  (exists_represents o).choose_spec

private theorem eq_of_pairwise {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a) :
    ∀ {l l' : List α}, l.Pairwise r → l'.Pairwise r → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: l, b :: l', hl, hl', h => by
    have ha : a ∈ b :: l' := (h a).1 List.mem_cons_self
    have hb : b ∈ a :: l := (h b).2 List.mem_cons_self
    have hp := List.pairwise_cons.1 hl
    have hp' := List.pairwise_cons.1 hl'
    have hab : a = b := by
      by_contra hne
      exact hr _ _ (hp.1 b ((List.mem_cons.1 hb).resolve_left (Ne.symm hne)))
        (hp'.1 a ((List.mem_cons.1 ha).resolve_left hne))
    subst hab
    have hna : a ∉ l := fun hm => hr _ _ (hp.1 a hm) (hp.1 a hm)
    have hna' : a ∉ l' := fun hm => hr _ _ (hp'.1 a hm) (hp'.1 a hm)
    refine congrArg (a :: ·) (eq_of_pairwise hr hp.2 hp'.2 fun x => ?_)
    have hx := h x
    simp only [List.mem_cons] at hx
    constructor
    · intro hm
      exact (hx.1 (Or.inr hm)).resolve_left fun e => hna (e ▸ hm)
    · intro hm
      exact (hx.2 (Or.inr hm)).resolve_left fun e => hna' (e ▸ hm)

/-- Two lists representing the same strict order coincide. -/
theorem Represents.eq {o : StrictTotalOrder (Option α)} {l l' : List α} (h : Represents o l)
    (h' : Represents o l') : l = l' :=
  eq_of_pairwise (fun _ _ => lt_asymm' o) h.2 h'.2 fun x => (h.1 x).trans (h'.1 x).symm

theorem Represents.nodup {o : StrictTotalOrder (Option α)} {l : List α} (h : Represents o l) :
    l.Nodup :=
  show l.Pairwise (· ≠ ·) from h.2.imp fun hab e => by subst e; exact o.irrefl _ hab

/-- In a list ranked by an asymmetric relation, the first `P`-element is the `P`-element ranked
above all other `P`-elements of the list. -/
theorem find?_eq_some_iff_of_pairwise {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a)
    {l : List α} (hl : l.Pairwise r) (P : α → Bool) (c : α) :
    l.find? P = some c ↔ c ∈ l ∧ P c = true ∧ ∀ d ∈ l, P d = true → d ≠ c → r c d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hp := List.pairwise_cons.1 hl
    by_cases hPa : P a = true
    · rw [List.find?_cons_of_pos hPa]
      constructor
      · intro e
        cases Option.some.inj e
        exact ⟨List.mem_cons_self, hPa,
          fun d hd _ hne => hp.1 d ((List.mem_cons.1 hd).resolve_left hne)⟩
      · rintro ⟨hc, -, hb⟩
        by_contra hne
        have hac : a ≠ c := fun e => hne (congrArg some e)
        exact hr _ _ (hb a List.mem_cons_self hPa hac)
          (hp.1 c ((List.mem_cons.1 hc).resolve_left (Ne.symm hac)))
    · rw [List.find?_cons_of_neg hPa, ih hp.2]
      constructor
      · rintro ⟨hc, hPc, hb⟩
        refine ⟨List.mem_cons_of_mem a hc, hPc, fun d hd hPd hne => hb d ?_ hPd hne⟩
        exact (List.mem_cons.1 hd).resolve_left fun e => hPa (e ▸ hPd)
      · rintro ⟨hc, hPc, hb⟩
        exact ⟨(List.mem_cons.1 hc).resolve_left (fun e => hPa (e ▸ hPc)), hPc,
          fun d hd => hb d (List.mem_cons_of_mem a hd)⟩

/-- Choosing from a reported list: the first listed option satisfying `P` is the `o`-best
acceptable option satisfying `P`. -/
theorem Represents.find?_eq_some_iff {o : StrictTotalOrder (Option α)} {l : List α}
    (h : Represents o l) (P : α → Bool) (c : α) :
    l.find? P = some c ↔ P c = true ∧ o.lt (some c) none ∧
      ∀ d, P d = true → ¬ o.lt (some d) (some c) := by
  rw [find?_eq_some_iff_of_pairwise (fun _ _ => lt_asymm' o) h.2]
  constructor
  · rintro ⟨hc, hPc, hb⟩
    refine ⟨hPc, (h.1 c).1 hc, fun d hPd hlt => ?_⟩
    by_cases hd : d ∈ l
    · by_cases e : d = c
      · subst e; exact o.irrefl _ hlt
      · exact lt_asymm' o (hb d hd hPd e) hlt
    · exact hd ((h.1 d).2 (o.trans hlt ((h.1 c).1 hc)))
  · rintro ⟨hPc, hacc, hb⟩
    exact ⟨(h.1 c).2 hacc, hPc, fun d _ hPd hne =>
      lt_of_not_lt' o (fun e => hne (Option.some.inj e).symm) (hb d hPd)⟩

/-- Nothing is chosen from a reported list exactly when no acceptable option satisfies `P`. -/
theorem Represents.find?_eq_none_iff {o : StrictTotalOrder (Option α)} {l : List α}
    (h : Represents o l) (P : α → Bool) :
    l.find? P = none ↔ ∀ d, P d = true → ¬ o.lt (some d) none := by
  rw [List.find?_eq_none]
  exact ⟨fun H d hPd hacc => H d ((h.1 d).2 hacc) hPd,
    fun H d hd hPd => H d hPd ((h.1 d).1 hd)⟩

variable [DecidableEq α]

/-- In an arbitrary list, possibly with repetitions, the first `P`-element is the `P`-element
whose first occurrence comes first. -/
theorem find?_eq_some_iff_idxOf {l : List α} (P : α → Bool) (c : α) :
    l.find? P = some c ↔ c ∈ l ∧ P c = true ∧ ∀ d ∈ l, P d = true → l.idxOf c ≤ l.idxOf d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hPa : P a = true
    · rw [List.find?_cons_of_pos hPa]
      constructor
      · intro e
        cases Option.some.inj e
        exact ⟨List.mem_cons_self, hPa, fun _ _ _ => by simp⟩
      · rintro ⟨-, -, hb⟩
        by_contra hne
        have hac : a ≠ c := fun e => hne (congrArg some e)
        have := hb a List.mem_cons_self hPa
        rw [List.idxOf_cons_self, List.idxOf_cons_ne t hac] at this
        omega
    · rw [List.find?_cons_of_neg hPa, ih]
      constructor
      · rintro ⟨hc, hPc, hb⟩
        have hca : a ≠ c := fun e => hPa (e ▸ hPc)
        refine ⟨List.mem_cons_of_mem a hc, hPc, fun d hd hPd => ?_⟩
        have hda : a ≠ d := fun e => hPa (e ▸ hPd)
        rw [List.idxOf_cons_ne t hca, List.idxOf_cons_ne t hda]
        exact Nat.succ_le_succ (hb d ((List.mem_cons.1 hd).resolve_left hda.symm) hPd)
      · rintro ⟨hc, hPc, hb⟩
        have hca : a ≠ c := fun e => hPa (e ▸ hPc)
        refine ⟨(List.mem_cons.1 hc).resolve_left hca.symm, hPc, fun d hd hPd => ?_⟩
        have hda : a ≠ d := fun e => hPa (e ▸ hPd)
        have := hb d (List.mem_cons_of_mem a hd) hPd
        rw [List.idxOf_cons_ne t hca, List.idxOf_cons_ne t hda] at this
        exact Nat.le_of_succ_le_succ this

variable [Fintype α]

/-- The rank behind an arbitrary list report: listed options by first occurrence, then `none`,
then the unlisted options in a fixed enumeration. -/
noncomputable def listKey (l : List α) : Option α → ℕ
  | none => l.length
  | some c => if c ∈ l then l.idxOf c else l.length + 1 + (Fintype.equivFin α c : ℕ)

theorem listKey_injective (l : List α) : Function.Injective (listKey l) := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some d =>
      simp only [listKey] at hxy
      split_ifs at hxy with hd
      · have := List.idxOf_lt_length_of_mem hd; omega
      · omega
  | some c =>
    cases y with
    | none =>
      simp only [listKey] at hxy
      split_ifs at hxy with hc
      · have := List.idxOf_lt_length_of_mem hc; omega
      · omega
    | some d =>
      simp only [listKey] at hxy
      split_ifs at hxy with hc hd hd
      · exact congrArg some ((List.idxOf_inj hc).1 hxy)
      · have := List.idxOf_lt_length_of_mem hc; omega
      · have := List.idxOf_lt_length_of_mem hd; omega
      · exact congrArg some ((Fintype.equivFin α).injective (Fin.ext (by omega)))

/-- The strict order induced by an arbitrary list report. -/
noncomputable def orderOfList (l : List α) : StrictTotalOrder (Option α) where
  lt x y := listKey l x < listKey l y
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total h := Nat.lt_or_gt_of_ne fun e => h (listKey_injective l e)

theorem orderOfList_lt_none_iff {l : List α} {c : α} :
    (orderOfList l).lt (some c) none ↔ c ∈ l := by
  change listKey l (some c) < listKey l none ↔ _
  simp only [listKey]
  split_ifs with hc
  · exact iff_of_true (List.idxOf_lt_length_of_mem hc) hc
  · exact iff_of_false (by omega) hc

theorem orderOfList_lt_iff_of_mem {l : List α} {c d : α} (hc : c ∈ l) (hd : d ∈ l) :
    (orderOfList l).lt (some c) (some d) ↔ l.idxOf c < l.idxOf d := by
  change listKey l (some c) < listKey l (some d) ↔ _
  simp [listKey, hc, hd]

/-- **List report equivalence.** An arbitrary list, repetitions allowed, chooses from every
menu exactly as the reported list of the strict order it induces. -/
theorem find?_prefList_orderOfList (l : List α) (P : α → Bool) :
    (prefList (orderOfList l)).find? P = l.find? P := by
  ext c
  rw [(represents_prefList _).find?_eq_some_iff, find?_eq_some_iff_idxOf, orderOfList_lt_none_iff]
  constructor
  · rintro ⟨hPc, hc, hb⟩
    exact ⟨hc, hPc, fun d hd hPd =>
      not_lt.1 fun hlt => hb d hPd ((orderOfList_lt_iff_of_mem hd hc).2 hlt)⟩
  · rintro ⟨hc, hPc, hb⟩
    refine ⟨hPc, hc, fun d hPd hlt => ?_⟩
    by_cases hd : d ∈ l
    · exact absurd (hb d hd hPd) (not_le.2 ((orderOfList_lt_iff_of_mem hd hc).1 hlt))
    · exact hd (orderOfList_lt_none_iff.1 ((orderOfList l).trans hlt
        (orderOfList_lt_none_iff.2 hc)))

/-- A list without repetitions is the reported list of the strict order it induces. -/
theorem represents_orderOfList {l : List α} (hl : l.Nodup) : Represents (orderOfList l) l := by
  refine ⟨fun c => orderOfList_lt_none_iff.symm, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [orderOfList_lt_iff_of_mem (List.getElem_mem hi) (List.getElem_mem hj),
    hl.idxOf_getElem, hl.idxOf_getElem]
  exact hij

end Lists

/-! ### Markets with the same choices -/

/-- Two contract markets with the same endpoints, hospital choices and doctor choices have the
same aggregate choices, the same stable sets and the same doctor-optimal stable set; the
reported lists themselves may differ. -/
theorem Market.congr_choices {D H X : Type*} [DecidableEq X] [Fintype X] {m m' : Market D H X}
    (hd : m.doctor = m'.doctor) (hh : m.hospital = m'.hospital) (hc : m.choose = m'.choose)
    (hdc : m.doctorChoice = m'.doctorChoice) :
    m.chooseD = m'.chooseD ∧ m.chooseH = m'.chooseH ∧ (∀ Y, m.IsStable Y ↔ m'.IsStable Y) ∧
      m.doctorOptimal = m'.doctorOptimal := by
  have hD : m.chooseD = m'.chooseD := by
    funext T; simp only [Market.chooseD, hd, hdc]
  have hH : m.chooseH = m'.chooseH := by
    funext T; simp only [Market.chooseH, hh, hc]
  have hstep : m.step = m'.step := by
    funext p; simp only [Market.step, Market.rejectD, Market.rejectH, hD, hH]
  refine ⟨hD, hH, fun Y => ?_, ?_⟩
  · simp only [Market.IsStable, hD, hH, hc]
  · simp only [Market.doctorOptimal, Market.doctorOffers, hstep]

/-! ### The contract market of an admissions problem -/

section Market

variable {S C : Type*} [DecidableEq S] [DecidableEq C]

/-- The students offering college `c` a contract in the menu `T`. -/
def applicants (T : Finset (S × C)) (c : C) : Finset S :=
  (T.filter fun x => x.2 = c).image Prod.fst

@[simp] theorem mem_applicants {T : Finset (S × C)} {c : C} {s : S} :
    s ∈ applicants T c ↔ (s, c) ∈ T := by
  simp [applicants]

theorem applicants_mono {T T' : Finset (S × C)} (h : T ⊆ T') (c : C) :
    applicants T c ⊆ applicants T' c := fun _ hs => mem_applicants.2 (h (mem_applicants.1 hs))

/-- College `c` chooses from a menu the contracts of its responsive top-`q c` choice among the
students offering it a contract; contracts naming other colleges are not chosen. -/
noncomputable def collegeChoice (q : C → ℕ) (cp : WPrefsSingle S C) (c : C)
    (T : Finset (S × C)) : Finset (S × C) :=
  (responsiveChoice (cp c) (q c) (applicants T c)).image fun s => (s, c)

theorem mem_collegeChoice {q : C → ℕ} {cp : WPrefsSingle S C} {c : C} {T : Finset (S × C)}
    {x : S × C} :
    x ∈ collegeChoice q cp c T ↔
      x.2 = c ∧ x.1 ∈ responsiveChoice (cp c) (q c) (applicants T c) := by
  obtain ⟨s, d⟩ := x
  simp only [collegeChoice, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨rfl, ha⟩
  · rintro ⟨rfl, h⟩; exact ⟨s, h, rfl, rfl⟩

/-- The contract market of an admissions problem with one contract `(s, c)` per student and
college: student `s` reports the list `dp s` of colleges, best first, and college `c` chooses
responsively with priority `cp c` and quota `q c`. -/
noncomputable def market (q : C → ℕ) (dp : S → List C) (cp : WPrefsSingle S C) :
    Market S C (S × C) where
  doctor := Prod.fst
  hospital := Prod.snd
  dpref s := (dp s).map fun c => (s, c)
  dpref_doctor _ x hx := by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    rfl
  choose := collegeChoice q cp
  choose_subset c T x hx := by
    obtain ⟨h1, h2⟩ := mem_collegeChoice.1 hx
    have := mem_applicants.1 ((mem_responsiveChoice _ _ _ _).1 h2).1
    rw [← h1] at this
    exact this
  hospital_of_mem_choose c T x hx := (mem_collegeChoice.1 hx).1
  doctor_injOn_choose c T x hx y hy h :=
    Prod.ext h ((mem_collegeChoice.1 hx).1.trans (mem_collegeChoice.1 hy).1.symm)
  choose_irc c T₁ T₂ h₁ h₂ := by
    unfold collegeChoice
    rw [responsiveChoice_irc (cp c) (q c) (u := applicants T₁ c) (t := applicants T₂ c) ?_
      (applicants_mono h₂ c)]
    intro s hs
    exact mem_applicants.2 (h₁ (mem_collegeChoice.2 ⟨rfl, hs⟩))

variable {q : C → ℕ} {dp : S → List C} {cp : WPrefsSingle S C}

/-! #### Incidence and choice fields -/

@[simp] theorem market_doctor : (market q dp cp).doctor = Prod.fst := rfl

@[simp] theorem market_hospital : (market q dp cp).hospital = Prod.snd := rfl

@[simp] theorem market_dpref (s : S) : (market q dp cp).dpref s = (dp s).map fun c => (s, c) :=
  rfl

@[simp] theorem market_choose : (market q dp cp).choose = collegeChoice q cp := rfl

/-- The contract between a student and a college is determined by its two endpoints. -/
theorem contract_eq (x : S × C) :
    x = ((market q dp cp).doctor x, (market q dp cp).hospital x) := rfl

omit [DecidableEq S] [DecidableEq C] in
/-- A contract-list report for student `s` is a college-list report. -/
theorem eq_map_snd {s : S} {L : List (S × C)} (h : ∀ x ∈ L, x.1 = s) :
    L = (L.map Prod.snd).map fun c => (s, c) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_id L]
  exact List.map_congr_left fun x hx => by simp [← h x hx]

/-- A student chooses the first listed college that offers it a contract in the menu. -/
theorem doctorChoice_market (s : S) (T : Finset (S × C)) :
    (market q dp cp).doctorChoice s T =
      ((dp s).find? fun c => decide ((s, c) ∈ T)).map fun c => (s, c) := by
  unfold Market.doctorChoice
  rw [market_dpref, List.find?_map]
  rfl

/-- College `c` chooses from a menu exactly its responsive choice among the applicants. -/
theorem applicants_choose (c : C) (T : Finset (S × C)) :
    applicants ((market q dp cp).choose c T) c =
      responsiveChoice (cp c) (q c) (applicants T c) := by
  ext s
  simp [mem_collegeChoice]

/-- College `c` chooses no contract naming another college. -/
theorem applicants_choose_of_ne {c d : C} (h : d ≠ c) (T : Finset (S × C)) :
    applicants ((market q dp cp).choose c T) d = ∅ := by
  ext s
  simp [mem_collegeChoice, h]

open Classical in
theorem mem_choose_market {c : C} {T : Finset (S × C)} {x : S × C} :
    x ∈ (market q dp cp).choose c T ↔ x.2 = c ∧ x ∈ T ∧ (cp c).lt (some x.1) none ∧
      ((applicants T c).filter fun a => (cp c).lt (some a) (some x.1)).card < q c := by
  rw [market_choose, mem_collegeChoice, mem_responsiveChoice, mem_applicants]
  constructor
  · rintro ⟨rfl, h, h'⟩; exact ⟨rfl, h, h'⟩
  · rintro ⟨rfl, h, h'⟩; exact ⟨rfl, h, h'⟩

/-- Responsive colleges' choices are substitutes. -/
theorem substitutes_market : (market q dp cp).Substitutes := by
  intro c T₁ T₂ h x hx
  obtain ⟨hx₂, hx₁⟩ := mem_inter.1 hx
  obtain ⟨hc, hs⟩ := mem_collegeChoice.1 hx₂
  refine mem_collegeChoice.2 ⟨hc, responsiveChoice_substitutes _ _ (applicants_mono h c) ?_ hs⟩
  rw [mem_applicants, ← hc]
  exact hx₁

/-- Responsive colleges' choices satisfy the law of aggregate demand. -/
theorem lawOfAggregateDemand_market : (market q dp cp).LawOfAggregateDemand := by
  intro c T₁ T₂ h
  simp only [market_choose, collegeChoice]
  rw [card_image_of_injective _ (fun a b e => (Prod.mk.inj e).1),
    card_image_of_injective _ (fun a b e => (Prod.mk.inj e).1)]
  exact responsiveChoice_lad _ _ (applicants_mono h c)

/-! #### Strict-order reports -/

variable [Fintype C]

/-- The contract market in which every student reports the list of its strict order. -/
noncomputable def admissionsMarket (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) :
    Market S C (S × C) :=
  market q (fun s => prefList (sp s)) cp

variable {sp : MPrefsSingle S C}

/-- A student chooses from a menu the contract with its best acceptable college there. -/
theorem doctorChoice_admissions_eq_some_iff {s : S} {T : Finset (S × C)} {x : S × C} :
    (admissionsMarket q sp cp).doctorChoice s T = some x ↔ x.1 = s ∧ x ∈ T ∧
      (sp s).lt (some x.2) none ∧ ∀ d, (s, d) ∈ T → ¬ (sp s).lt (some d) (some x.2) := by
  rw [admissionsMarket, doctorChoice_market, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hT, hacc, hb⟩ := ((represents_prefList _).find?_eq_some_iff _ _).1 hc
    exact ⟨rfl, by simpa using hT, hacc, fun d hd => hb d (by simpa using hd)⟩
  · obtain ⟨s', c⟩ := x
    rintro ⟨rfl, hT, hacc, hb⟩
    exact ⟨c, ((represents_prefList _).find?_eq_some_iff _ _).2
      ⟨by simpa using hT, hacc, fun d hd => hb d (by simpa using hd)⟩, rfl⟩

/-- A student chooses nothing exactly when no acceptable college offers it a contract. -/
theorem doctorChoice_admissions_eq_none_iff {s : S} {T : Finset (S × C)} :
    (admissionsMarket q sp cp).doctorChoice s T = none ↔
      ∀ d, (s, d) ∈ T → ¬ (sp s).lt (some d) none := by
  rw [admissionsMarket, doctorChoice_market, Option.map_eq_none_iff,
    (represents_prefList _).find?_eq_none_iff]
  simp only [decide_eq_true_eq]

theorem mem_chooseD_admissions {T : Finset (S × C)} {x : S × C} :
    x ∈ (admissionsMarket q sp cp).chooseD T ↔ x ∈ T ∧ (sp x.1).lt (some x.2) none ∧
      ∀ d, (x.1, d) ∈ T → ¬ (sp x.1).lt (some d) (some x.2) := by
  rw [Market.mem_chooseD, doctorChoice_admissions_eq_some_iff]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-! #### Arbitrary list reports -/

/-- **List report equivalence.** Under arbitrary list reports, repetitions allowed, students
choose from every menu exactly as under the strict orders the lists induce. -/
theorem doctorChoice_market_eq (dp : S → List C) :
    (market q dp cp).doctorChoice =
      (admissionsMarket q (fun s => orderOfList (dp s)) cp).doctorChoice := by
  funext s T
  rw [admissionsMarket, doctorChoice_market, doctorChoice_market, find?_prefList_orderOfList]

/-- Arbitrary list reports and the strict orders they induce give the same stable sets and the
same doctor-optimal stable set. -/
theorem market_congr_orderOfList [Fintype S] (dp : S → List C) :
    (∀ Y, (market q dp cp).IsStable Y ↔
      (admissionsMarket q (fun s => orderOfList (dp s)) cp).IsStable Y) ∧
    (market q dp cp).doctorOptimal =
      (admissionsMarket q (fun s => orderOfList (dp s)) cp).doctorOptimal :=
  let h := Market.congr_choices (m := market q dp cp)
    (m' := admissionsMarket q (fun s => orderOfList (dp s)) cp) rfl rfl rfl
    (doctorChoice_market_eq dp)
  ⟨h.2.2.1, h.2.2.2⟩

/-- A strict order is recovered, on its acceptable options, from its reported list: the list
report of `sp s` induces a strict order choosing exactly as `sp s`. -/
theorem admissionsMarket_orderOfList_prefList :
    (admissionsMarket q (fun s => orderOfList (prefList (sp s))) cp).doctorChoice =
      (admissionsMarket q sp cp).doctorChoice :=
  (doctorChoice_market_eq (fun s => prefList (sp s))).symm

end Market

/-! ### Assignments as sets of contracts -/

section Graph

variable {S C : Type*} [DecidableEq S] [DecidableEq C] [Fintype S] [Fintype C]
  {q : C → ℕ} {sp : MPrefsSingle S C} {cp : WPrefsSingle S C}

/-- The contracts of an assignment: `(s, c)` for each student `s` assigned to `c`. -/
def graph (a : S → Option C) : Finset (S × C) := univ.filter fun x => a x.1 = some x.2

omit [DecidableEq S] in
@[simp] theorem mem_graph {a : S → Option C} {x : S × C} : x ∈ graph a ↔ a x.1 = some x.2 := by
  simp [graph]

omit [DecidableEq S] in
/-- The graph is a faithful encoding of assignments. -/
theorem graph_injective : Function.Injective (graph : (S → Option C) → Finset (S × C)) := by
  intro a b h
  funext s
  ext c
  simpa using congrArg (fun Y => (s, c) ∈ Y) h

@[simp] theorem applicants_graph (a : S → Option C) (c : C) :
    applicants (graph a) c = roster a c := by
  ext s
  simp

omit [Fintype S] in
theorem substitutes_admissions : (admissionsMarket q sp cp).Substitutes := substitutes_market

omit [Fintype S] in
theorem lawOfAggregateDemand_admissions : (admissionsMarket q sp cp).LawOfAggregateDemand :=
  lawOfAggregateDemand_market

/-- **Representation of stability.** The graph of a feasible assignment is stable in the
contract market (both sides choose it, and no college with the students it names prefers a
different set of contracts) exactly when the assignment is pairwise stable: individually rational
for students and colleges, with no student-college pair blocking by vacancy or replacement. -/
theorem isStable_graph_iff (a : Assignment S C q) :
    (admissionsMarket q sp cp).IsStable (graph a.assign) ↔ IsStable sp cp a := by
  classical
  constructor
  · rintro ⟨hD, hH, hnb⟩
    have hY : ∀ s c, a.assign s = some c → (s, c) ∈ graph a.assign := fun s c h => mem_graph.2 h
    have hacc : ∀ s c, a.assign s = some c → (sp s).lt (some c) none := by
      intro s c hs
      have hm : (s, c) ∈ (admissionsMarket q sp cp).chooseD (graph a.assign) := by
        rw [hD]; exact hY s c hs
      exact (mem_chooseD_admissions.1 hm).2.1
    have hirS : ∀ s, ¬ (sp s).lt none (a.assign s) := by
      intro s h
      cases hs : a.assign s with
      | none => rw [hs] at h; exact (sp s).irrefl _ h
      | some c => rw [hs] at h; exact lt_asymm' _ (hacc s c hs) h
    have hirC : ∀ s c, a.assign s = some c → ¬ (cp c).lt none (some s) := by
      intro s c hs h
      have hm : (s, c) ∈ (admissionsMarket q sp cp).chooseH (graph a.assign) := by
        rw [hH]; exact hY s c hs
      exact lt_asymm' _ (mem_choose_market.1 (Market.mem_chooseH.1 hm)).2.2.1 h
    refine ⟨hirS, hirC, ?_⟩
    rintro s c ⟨hpref, hcoll⟩
    have hnot : a.assign s ≠ some c := fun h => by
      rw [h] at hpref; exact (sp s).irrefl _ hpref
    have hxY : (s, c) ∉ graph a.assign := fun h => hnot (mem_graph.1 h)
    have hcacc : (sp s).lt (some c) none := by
      cases h : a.assign s with
      | none => rw [h] at hpref; exact hpref
      | some d => rw [h] at hpref; exact (sp s).trans hpref (hacc s d h)
    obtain ⟨Z, hZdef⟩ : ∃ Z,
        Z = (admissionsMarket q sp cp).choose c (insert (s, c) (graph a.assign)) := ⟨_, rfl⟩
    have hZsub : Z ⊆ insert (s, c) (graph a.assign) := by
      rw [hZdef]; exact Market.choose_subset _ _ _
    have hZc : ∀ z ∈ Z, z.2 = c := by
      intro z hz; rw [hZdef] at hz; exact Market.hospital_of_mem_choose _ _ _ z hz
    have h1 : Z = (admissionsMarket q sp cp).choose c (graph a.assign ∪ Z) := by
      rw [Market.choose_irc _ c _ _ (by rw [← hZdef]; exact subset_union_right)
        (union_subset (subset_insert _ _) hZsub), hZdef]
    have h2 : Z ⊆ (admissionsMarket q sp cp).chooseD (graph a.assign ∪ Z) := by
      intro z hz
      obtain ⟨t, e⟩ := z
      have hec : e = c := hZc _ hz
      rw [hec] at hz ⊢
      have hmem := hZsub hz
      refine mem_chooseD_admissions.2 ⟨mem_union_right _ hz, ?_, fun d hd => ?_⟩
      · rcases mem_insert.1 hmem with h | h
        · cases h; exact hcacc
        · exact hacc _ _ (mem_graph.1 h)
      · rcases mem_insert.1 hmem with h | h
        · cases h
          rcases mem_union.1 hd with hdY | hdZ
          · have had : a.assign s = some d := mem_graph.1 hdY
            rw [had] at hpref
            exact lt_asymm' _ hpref
          · have hdc : d = c := hZc _ hdZ
            rw [hdc]; exact (sp _).irrefl _
        · have hat : a.assign t = some c := mem_graph.1 h
          rcases mem_union.1 hd with hdY | hdZ
          · have hdt : a.assign t = some d := mem_graph.1 hdY
            rw [Option.some.inj (hdt.symm.trans hat)]; exact (sp _).irrefl _
          · have hdc : d = c := hZc _ hdZ
            rw [hdc]; exact (sp _).irrefl _
    have h3 := hnb c Z h1 h2
    have hroster : ∀ u ∈ applicants (insert (s, c) (graph a.assign)) c, u ≠ s →
        u ∈ roster a.assign c := by
      intro u hu hus
      rcases mem_insert.1 (mem_applicants.1 hu) with e | e
      · exact absurd (Prod.mk.inj e).1 hus
      · exact mem_roster.2 (mem_graph.1 e)
    have hxZ : (s, c) ∈ Z := by
      rw [hZdef]
      refine mem_choose_market.2 ⟨rfl, mem_insert_self _ _, ?_, ?_⟩
      · rcases hcoll with ⟨-, hv⟩ | ⟨t, ht, hst⟩
        · exact hv
        · exact (cp c).trans hst (lt_of_not_lt' _ (by simp) (hirC t c ht))
      · rcases hcoll with ⟨hv, -⟩ | ⟨t, ht, hst⟩
        · refine lt_of_le_of_lt (card_le_card fun u hu => ?_) hv
          obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
          exact hroster u hu1 fun e => by subst e; exact (cp c).irrefl _ hu2
        · refine lt_of_lt_of_le (card_lt_card ?_) (a.capacity c)
          refine (ssubset_iff_of_subset fun u hu => ?_).2 ⟨t, mem_roster.2 ht, fun htf => ?_⟩
          · obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
            exact hroster u hu1 fun e => by subst e; exact (cp c).irrefl _ hu2
          · exact lt_asymm' _ hst (mem_filter.1 htf).2
    rw [h3] at hxZ
    exact hxY (Market.choose_subset _ _ _ hxZ)
  · rintro ⟨hirS, hirC, hnb⟩
    have hacc : ∀ s c, a.assign s = some c → (sp s).lt (some c) none := fun s c h =>
      lt_of_not_lt' _ (by simp) (h ▸ hirS s)
    have hD : (admissionsMarket q sp cp).chooseD (graph a.assign) = graph a.assign := by
      refine Subset.antisymm (Market.chooseD_subset _) fun x hx => ?_
      have hx' := mem_graph.1 hx
      refine mem_chooseD_admissions.2 ⟨hx, hacc _ _ hx', fun d hd => ?_⟩
      have hd' : a.assign x.1 = some d := mem_graph.1 hd
      rw [Option.some.inj (hd'.symm.trans hx')]
      exact (sp x.1).irrefl _
    have hH : (admissionsMarket q sp cp).chooseH (graph a.assign) = graph a.assign := by
      refine Subset.antisymm (Market.chooseH_subset _) fun x hx => ?_
      have hx' := mem_graph.1 hx
      refine Market.mem_chooseH.2 (mem_choose_market.2 ⟨rfl, hx, ?_, ?_⟩)
      · exact lt_of_not_lt' _ (by simp) (hirC x.1 x.2 hx')
      · rw [applicants_graph]
        exact lt_of_lt_of_le (card_lt_card (filter_ssubset.2
          ⟨x.1, mem_roster.2 hx', (cp x.2).irrefl _⟩)) (a.capacity x.2)
    refine ⟨hD, hH, fun c Z hZ hZD => ?_⟩
    by_cases hsub : Z ⊆ graph a.assign
    · rwa [union_eq_left.2 hsub] at hZ
    exfalso
    obtain ⟨⟨s, c'⟩, hzZ, hzY⟩ := not_subset.1 hsub
    have hzD := mem_chooseD_admissions.1 (hZD hzZ)
    rw [hZ] at hzZ
    obtain ⟨hzc, -, hzacc, hzcnt⟩ := mem_choose_market.1 hzZ
    dsimp only at hzc hzacc hzcnt hzD
    subst hzc
    obtain ⟨-, hsacc, hsbest⟩ := hzD
    have hnot : a.assign s ≠ some c' := fun h => hzY (mem_graph.2 h)
    have hpref : (sp s).lt (some c') (a.assign s) := by
      cases h : a.assign s with
      | none => exact hsacc
      | some d =>
        have hd : d ≠ c' := fun e => hnot (h.trans (congrArg some e))
        exact lt_of_not_lt' _ (fun e => hd (Option.some.inj e).symm)
          (hsbest d (mem_union_left _ (mem_graph.2 h)))
    apply hnb s c' ⟨hpref, ?_⟩
    by_cases hinc : ∃ t, a.assign t = some c' ∧ (cp c').lt (some s) (some t)
    · exact Or.inr hinc
    · refine Or.inl ⟨lt_of_le_of_lt (card_le_card fun t ht => ?_) hzcnt, hzacc⟩
      have ht' := mem_roster.1 ht
      refine mem_filter.2 ⟨mem_applicants.2 (mem_union_left _ (mem_graph.2 ht')), ?_⟩
      have hts : t ≠ s := fun e => hnot (e ▸ ht')
      exact lt_of_not_lt' _ (fun e => hts (Option.some.inj e)) (fun h => hinc ⟨t, ht', h⟩)

/-- Every stable set of contracts is the graph of a feasible assignment. -/
theorem exists_graph_of_isStable {Y : Finset (S × C)}
    (hY : (admissionsMarket q sp cp).IsStable Y) : ∃ a : Assignment S C q, graph a.assign = Y := by
  classical
  have halloc := hY.isAllocation
  let f : S → Option C := fun s => if h : ∃ c, (s, c) ∈ Y then some h.choose else none
  have hf : ∀ s c, f s = some c ↔ (s, c) ∈ Y := by
    intro s c
    by_cases h : ∃ c, (s, c) ∈ Y
    · simp only [f, h, ↓reduceDIte, Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hc; exact (Prod.mk.inj (halloc _ h.choose_spec _ hc rfl)).2
    · simp only [f, h, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun hc => h ⟨c, hc⟩
  refine ⟨⟨f, fun c => ?_⟩, ?_⟩
  · calc (roster f c).card ≤ (responsiveChoice (cp c) (q c) (applicants Y c)).card := by
          apply card_le_card
          intro s hs
          have hm : (s, c) ∈ (admissionsMarket q sp cp).chooseH Y := by
            rw [hY.2.1]; exact (hf s c).1 (mem_roster.1 hs)
          exact (mem_collegeChoice.1 (Market.mem_chooseH.1 hm)).2
      _ ≤ q c := by rw [card_responsiveChoice]; exact min_le_left _ _
  · ext x
    rw [mem_graph]
    exact hf x.1 x.2

/-- Stable sets of contracts are exactly the graphs of pairwise stable assignments. -/
theorem isStable_iff_exists_graph {Y : Finset (S × C)} :
    (admissionsMarket q sp cp).IsStable Y ↔
      ∃ a : Assignment S C q, IsStable sp cp a ∧ graph a.assign = Y := by
  constructor
  · intro hY
    obtain ⟨a, ha⟩ := exists_graph_of_isStable hY
    refine ⟨a, (isStable_graph_iff a).1 ?_, ha⟩
    rw [ha]; exact hY
  · rintro ⟨a, ha, rfl⟩
    exact (isStable_graph_iff a).2 ha

/-- Pairwise stable assignments correspond bijectively, by their graphs, to stable sets of
contracts. -/
noncomputable def stableEquiv (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) :
    {a : Assignment S C q // IsStable sp cp a} ≃
      {Y : Finset (S × C) // (admissionsMarket q sp cp).IsStable Y} where
  toFun a := ⟨graph a.1.assign, (isStable_graph_iff a.1).2 a.2⟩
  invFun Y := ⟨(exists_graph_of_isStable Y.2).choose, (isStable_graph_iff _).1 (by
    rw [(exists_graph_of_isStable Y.2).choose_spec]; exact Y.2)⟩
  left_inv a := Subtype.ext (Assignment.ext (graph_injective
    (exists_graph_of_isStable ((isStable_graph_iff a.1).2 a.2)).choose_spec))
  right_inv Y := Subtype.ext (exists_graph_of_isStable Y.2).choose_spec

/-- **Doctor-optimal is resident-proposing deferred acceptance.** The doctor-optimal stable set
of the contract market is the graph of the collapsed resident-proposing deferred acceptance
assignment: both are stable, each student weakly prefers the first to every stable set and the
second to every stable assignment, and preferences are strict. -/
theorem doctorOptimal_eq_graph_residentDA :
    (admissionsMarket q sp cp).doctorOptimal = graph (residentDA q sp cp).assign := by
  have hs := substitutes_admissions (q := q) (sp := sp) (cp := cp)
  obtain ⟨v, hv, hvY⟩ := isStable_iff_exists_graph.1 (Market.isStable_doctorOptimal hs)
  have hr := residentDA_stable q sp cp
  have hZ := (isStable_graph_iff (residentDA q sp cp)).2 hr
  have spec := (Market.doctorOptimal_spec hs hZ).1
  rw [← hvY] at spec ⊢
  congr 1
  funext s
  have hopt := residentDA_optimal q sp cp v hv s
  by_contra hne
  rcases (sp s).total hne with hlt | hlt
  · exact hopt hlt
  · have hs' := spec s
    cases hr' : (residentDA q sp cp).assign s with
    | none =>
      rw [hr'] at hlt
      exact hv.1 s hlt
    | some d =>
      rw [hr'] at hlt
      have hdacc : (sp s).lt (some d) none := by
        have := hr.1 s; rw [hr'] at this; exact lt_of_not_lt' _ (by simp) this
      have hdmem : (s, d) ∈ graph v.assign ∪ graph (residentDA q sp cp).assign :=
        mem_union_right _ (mem_graph.2 hr')
      cases hvs : v.assign s with
      | none =>
        have hn : (admissionsMarket q sp cp).doctorChoice s (graph v.assign) = none := by
          refine doctorChoice_admissions_eq_none_iff.2 fun d' hd' => ?_
          have h' : v.assign s = some d' := mem_graph.1 hd'
          rw [hvs] at h'
          exact absurd h' (by simp)
        rw [hn] at hs'
        exact doctorChoice_admissions_eq_none_iff.1 hs' d hdmem hdacc
      | some c =>
        rw [hvs] at hlt
        have hc : (admissionsMarket q sp cp).doctorChoice s (graph v.assign) = some (s, c) := by
          refine doctorChoice_admissions_eq_some_iff.2 ⟨rfl, mem_graph.2 hvs, ?_, fun d' hd' => ?_⟩
          · have := hv.1 s; rw [hvs] at this; exact lt_of_not_lt' _ (by simp) this
          · have h' : v.assign s = some d' := mem_graph.1 hd'
            rw [Option.some.inj (h'.symm.trans hvs)]
            exact (sp s).irrefl _
        rw [hc] at hs'
        exact (doctorChoice_admissions_eq_some_iff.1 hs').2.2.2 d hdmem hlt

/-- Under arbitrary list reports, the doctor-optimal stable set is the graph of resident DA
run on the strict orders the lists induce. -/
theorem doctorOptimal_market_eq (dp : S → List C) :
    (market q dp cp).doctorOptimal =
      graph (residentDA q (fun s => orderOfList (dp s)) cp).assign :=
  (market_congr_orderOfList dp).2.trans doctorOptimal_eq_graph_residentDA

end Graph

end MathlibExt.GameTheory.Matching.Contracts.Admissions
