/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.PCPUndecidable
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Disjoint

import CSLibExt.Computability.Decidability.Closure

/-!
# Emptiness of one-dimensional array insertion P systems is undecidable

`Cslib.Decidability.ArrayInsertionPSystem.arrayInsertionPSystem_emptiness_undecidable`
reduces the Post correspondence problem to the existence of a halting terminal computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.ArrayInsertionPSystem

/-- A nonblank cell: its integer position and its alphabet symbol. -/
abbrev Cell := ℤ × ℕ

/-- A finite array representative. Valid representatives have at most one symbol per position. -/
abbrev ArrayRep := Finset Cell

/-- Translate every occupied position by the same integer. -/
def translate (t : ℤ) (a : ArrayRep) : ArrayRep :=
  a.image fun c => (t + c.1, c.2)

theorem translate_zero (a : ArrayRep) : translate 0 a = a := by
  simp [translate]

theorem translate_add (s t : ℤ) (a : ArrayRep) :
    translate s (translate t a) = translate (s + t) a := by
  simp [translate, Finset.image_image, Function.comp_def, add_assoc]

/-- Arrays are identified under translation; the finite set forgets the order of cells. -/
def translationSetoid : Setoid ArrayRep where
  r a b := ∃ t : ℤ, b = translate t a
  iseqv := ⟨fun a => ⟨0, (translate_zero a).symm⟩,
    fun {a b} ⟨t, h⟩ => ⟨-t, by simp [h, translate_add, translate_zero]⟩,
    fun {a b c} ⟨s, h₁⟩ ⟨t, h₂⟩ => ⟨t + s, by simp [h₂, h₁, translate_add]⟩⟩

/-- A one-dimensional array up to translation, with all unlisted positions blank. -/
abbrev Array1D := Quotient translationSetoid

/-- A cell in a finite rule domain; `none` denotes the blank symbol. -/
abbrev RuleCell := ℤ × Option ℕ

/-- The full domain of a rule array, including positions assigned the blank symbol. -/
def domain (a : List RuleCell) : Finset ℤ := (a.map Prod.fst).toFinset

/-- The nonblank shape and symbols of a rule array. -/
def occupied (a : List RuleCell) : ArrayRep :=
  (a.filterMap fun c => c.2.map fun x => (c.1, x)).toFinset

/-- Routing targets: `none` is here, `some none` is out, and `some (some h)` is into `h`.
The untargeted `in` is omitted; Lemma 3 uses only named inner targets and `out`. -/
abbrev Target := Option (Option ℕ)

/-- An insertion rule `((W₁, A₁), (W₂, A₂))`, its source membrane, and its target.
Both finite domains retain blank cells, with `Aᵢ` valued in the alphabet plus blank. -/
abbrev Rule := (List RuleCell × List RuleCell) × ℕ × Target

/-- Finite system data: alphabet size, terminal symbols, membrane parents, axiom, rules,
and initial membrane. Membrane `0` is the skin, and parents precede their children.
Lists, products, integers, naturals and options use Mathlib's primitive recursive encodings. -/
abbrev System := ℕ × List ℕ × List ℕ × List Cell × List Rule × ℕ

/-- The parent of a membrane; the skin is its own parent. -/
def parent (parents : List ℕ) (h : ℕ) : ℕ := parents.getD h 0

/-- Valid finite rule domains over the alphabet `0, …, n - 1`, including blank positions. -/
def ValidCells (n : ℕ) (a : List RuleCell) : Prop :=
  (a.map Prod.fst).Nodup ∧ ∀ c ∈ a, ∀ x ∈ c.2, x < n

/-- Valid finite-map syntax for the axiom's nonblank cells. -/
def ValidArrayCells (n : ℕ) (a : List Cell) : Prop :=
  (a.map Prod.fst).Nodup ∧ ∀ c ∈ a, c.2 < n

/-- Legal routing in the membrane tree. Out moves from a nonskin membrane to its parent;
named `in_h` moves to an immediate child. Untargeted `in` is omitted as in `Target`. -/
def Routes (parents : List ℕ) (h : ℕ) (target : Target) (h' : ℕ) : Prop :=
  match target with
  | none => h' = h
  | some none => h ≠ 0 ∧ h' = parent parents h
  | some (some j) => j < parents.length ∧ j ≠ 0 ∧ parent parents j = h ∧ h' = j

/-- Well-formed insertion-only systems: a finite nonempty alphabet and terminal subset,
a rooted membrane tree, a finite axiom, and finite rules with disjoint full domains `W₁`, `W₂`
and nonempty union of nonblank shapes. The parent numbering labels finite rooted trees. -/
def WellFormed : System → Prop
  | (n, terminals, parents, seed, rules, initial) =>
    0 < n ∧ (∀ x ∈ terminals, x < n) ∧ parents ≠ [] ∧ parent parents 0 = 0 ∧
      (∀ h, 0 < h → h < parents.length → parent parents h < h) ∧
      initial < parents.length ∧ ValidArrayCells n seed ∧
      ∀ r ∈ rules, ValidCells n r.1.1 ∧ ValidCells n r.1.2 ∧
        Disjoint (domain r.1.1) (domain r.1.2) ∧
        (occupied r.1.1 ∪ occupied r.1.2).Nonempty ∧
        r.2.1 < parents.length ∧ ∃ h', Routes parents r.2.1 r.2.2 h'

/-- Height counts nesting edges: the skin has depth zero and its children have depth one. -/
def HeightAtMost (k : ℕ) : System → Prop
  | (_, _, parents, _, _, _) =>
    ∀ h, h < parents.length → (parent parents)^[k] h = 0

/-- On a nonempty array, match every translated context cell, including required blanks,
require the full translated insertion domain to be blank, and insert its nonblank cells.
Occupied cells outside the rule are preserved. -/
def Inserts (r : List RuleCell × List RuleCell) (a b : ArrayRep) : Prop :=
  a.Nonempty ∧ ∃ t : ℤ,
    (∀ c ∈ r.1, match c.2 with
      | none => t + c.1 ∉ a.image Prod.fst
      | some x => (t + c.1, x) ∈ a) ∧
    Disjoint ((domain r.2).image fun i => t + i) (a.image Prod.fst) ∧
    b = a ∪ translate t (occupied r.2)

/-- A configuration contains one current membrane and one current array. -/
abbrev Configuration := ℕ × ArrayRep

/-- A sequential computation step applies one insertion rule in the current membrane,
then routes the resulting array. -/
def Step : System → Configuration → Configuration → Prop
  | (_, _, parents, _, rules, _), c, c' =>
    ∃ r ∈ rules, r.2.1 = c.1 ∧ Inserts r.1 c.2 c'.2 ∧
      Routes parents c.1 r.2.2 c'.1

/-- Terminal results of halting computations, taken up to translation. A zero-step
computation contributes only when its initial configuration is already terminal and halted. -/
def terminalLanguage : System → Set Array1D
  | p@(_, terminals, _, seed, _, initial) =>
    {a | ∃ c : Configuration,
      Relation.ReflTransGen (Step p) (initial, seed.toFinset) c ∧
      (¬∃ c', Step p c c') ∧ (∀ x ∈ c.2, x.2 ∈ terminals) ∧
      Quotient.mk translationSetoid c.2 = a}

open Encodable Relation

variable {α : Type} [Primcodable α]

private def code (s : ℕ) (a : α) : ℕ := 2 * encode a + 2 + s

private def pos (s i : ℕ) : ℤ := 2 * (i : ℤ) + (s : ℤ)

/-- The even and odd tracks each have an origin symbol followed by a word. -/
private def row (s : ℕ) (w : List α) : ArrayRep :=
  insert ((s : ℤ), s) ((w.zipIdx.map fun (a, i) ↦ (pos s (i + 1), code s a)).toFinset)

private def tracks (u v : List α) : ArrayRep := row 0 u ∪ row 1 v

private def payload (s : ℕ) (w : List α) : List RuleCell :=
  w.zipIdx.map fun (a, i) ↦ (pos 0 (i + 1), some (code s a))

private def seed : List Cell := [(0, 0), (1, 1)]

private def idle (h : ℕ) : Rule := (([(0, some 0)], []), h, none)

/-- A zero-length append still tests that the next cell is blank. -/
private def pushPayload (s : ℕ) (w : List α) : List RuleCell :=
  if w.isEmpty then [(2, none)] else payload s w

private def push (s h : ℕ) (target : Target) (x : ℕ) (w : List α) : Rule :=
  (([(0, some x)], pushPayload s w), h, target)

private def finish (a : α) : Rule :=
  (([(0, some (code 0 a)), (1, some (code 1 a)), (2, none), (3, none)], []),
    0, some (some 1))

private def reject (a b : α) : Rule :=
  (([(0, some (code 0 a)), (1, some (code 1 b))], []), 1, none)

private noncomputable def alphabet (α : Type) [Fintype α] : List α := Finset.univ.toList

omit [Primcodable α] in
private theorem mem_alphabet [Fintype α] (a : α) : a ∈ alphabet α := by
  simp [alphabet]

private def bound (α : Type) [Primcodable α] [Fintype α] : ℕ :=
  4 + 2 * Finset.univ.sup (encode : α → ℕ)

private theorem code_lt [Fintype α] (a : α) {s : ℕ} (hs : s ≤ 1) :
    code s a < bound α := by
  have := Finset.le_sup (f := encode) (Finset.mem_univ a)
  unfold code bound
  omega

private def parents (n : ℕ) : List ℕ := List.replicate (n + 2) 0

private theorem length_parents (n : ℕ) : (parents n).length = n + 2 := by
  simp [parents]

private theorem parent_parents (n h : ℕ) : parent (parents n) h = 0 := by
  by_cases hh : h < n + 2
  · simp [parent, parents, List.getD_eq_getElem?_getD, hh]
  · simp [parent, parents, List.getD_eq_getElem?_getD, hh]

private noncomputable def anchors (α : Type) [Primcodable α] [Fintype α] (s : ℕ) : List ℕ :=
  s :: (alphabet α).map (code s)

private noncomputable def tileRules [Fintype α] (d : Post.Domino α) (i : ℕ) : List Rule :=
  idle (i + 2) ::
    ((anchors α 0).map (fun x ↦ push 0 0 (some (some (i + 2))) x d.1) ++
      (anchors α 1).map (fun x ↦ push 1 (i + 2) (some none) x d.2))

private noncomputable def finalRules (α : Type) [Primcodable α] [Fintype α] : List Rule :=
  (alphabet α).flatMap fun a ↦ ((alphabet α).filter fun b ↦ encode a != encode b).map (reject a)

private noncomputable def rules [Fintype α] (P : List (Post.Domino α)) : List Rule :=
  idle 0 :: ((alphabet α).map finish ++ finalRules α ++
    P.zipIdx.flatMap fun (d, i) ↦ tileRules d i)

private noncomputable def system [Fintype α] (P : List (Post.Domino α)) : System :=
  (bound α, List.range (bound α), parents P.length, seed, rules P, 0)

private theorem mem_row {s : ℕ} {w : List α} {p : ℤ} {x : ℕ} :
    (p, x) ∈ row s w ↔ (p = s ∧ x = s) ∨
      ∃ a i, w[i]? = some a ∧ p = pos s (i + 1) ∧ x = code s a := by
  simp only [row, Finset.mem_insert, List.mem_toFinset, List.mem_map, Prod.mk.injEq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨a, i⟩, hi, rfl, rfl⟩
    exact ⟨a, i, List.mem_zipIdx_iff_getElem?.mp hi, rfl, rfl⟩
  · rintro ⟨a, i, hi, rfl, rfl⟩
    exact ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl, rfl⟩

private theorem row_mem_tracks {s : ℕ} (hs : s ≤ 1) {u v : List α} {p : ℤ} {x : ℕ}
    (hx : x % 2 = s) :
    (p, x) ∈ tracks u v ↔ (p, x) ∈ row s (if s = 0 then u else v) := by
  have side {j : ℕ} (hj : j ≤ 1) (h : (p, x) ∈ row j (if j = 0 then u else v)) : x % 2 = j := by
    rcases mem_row.mp h with ⟨_, rfl⟩ | ⟨a, i, _, _, rfl⟩
    · omega
    · unfold code
      omega
  simp only [tracks, Finset.mem_union]
  have hcases : s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl
  · exact or_iff_left (fun h ↦ by have := side (j := 1) (by decide) h; omega)
  · exact or_iff_right (fun h ↦ by have := side (j := 0) (by decide) h; omega)

private theorem origin_mem (u v : List α) : (0, 0) ∈ tracks u v :=
  Finset.mem_union_left _ (mem_row.mpr (Or.inl ⟨rfl, rfl⟩))

private theorem position_mem {s : ℕ} {w : List α} {i : ℕ} (hi : i ≤ w.length) :
    ∃ x, (pos s i, x) ∈ row s w ∧ (x = s ∨ ∃ a : α, x = code s a) := by
  cases i with
  | zero => exact ⟨s, mem_row.mpr (Or.inl ⟨by simp [pos], rfl⟩), Or.inl rfl⟩
  | succ i =>
    have hi' : i < w.length := by omega
    exact ⟨code s w[i], mem_row.mpr (Or.inr ⟨w[i], i, by simp [hi'], rfl, rfl⟩),
      Or.inr ⟨w[i], rfl⟩⟩

private theorem position_blank {u v : List α} {s i : ℕ} (hs : s ≤ 1)
    (hi : (if s = 0 then u else v).length < i) :
    pos s i ∉ (tracks u v).image Prod.fst := by
  simp only [Finset.mem_image, tracks, Finset.mem_union]
  rintro ⟨⟨p, x⟩, h | h, rfl⟩
  · rcases mem_row.mp h with ⟨h, _⟩ | ⟨a, j, hj, h, _⟩
    · simp only [pos] at h
      split at hi <;> omega
    · have := List.getElem?_eq_some_iff.mp hj
      obtain ⟨hj', _⟩ := this
      simp only [pos, Nat.cast_add, Nat.cast_one] at h
      split at hi <;> omega
  · rcases mem_row.mp h with ⟨h, _⟩ | ⟨a, j, hj, h, _⟩
    · simp only [pos, Nat.cast_one] at h
      split at hi <;> omega
    · obtain ⟨hj', _⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [pos, Nat.cast_add, Nat.cast_one] at h
      split at hi <;> omega

private theorem domain_payload {s : ℕ} {w : List α} {p : ℤ} :
    p ∈ domain (payload s w) ↔ ∃ i < w.length, p = pos 0 (i + 1) := by
  simp only [domain, payload, List.map_map, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨a, i⟩, hi, rfl⟩
    exact ⟨i, (List.mem_zipIdx' hi).1, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(w[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), rfl⟩

private theorem domain_pushPayload {s : ℕ} {w : List α} {p : ℤ} :
    p ∈ domain (pushPayload s w) ↔ p = 2 ∨ p ∈ domain (payload s w) := by
  cases w with
  | nil => simp [pushPayload, domain, payload]
  | cons a w =>
    simp only [pushPayload, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    refine ⟨Or.inr, ?_⟩
    rintro (rfl | h)
    · exact domain_payload.mpr ⟨0, by simp, rfl⟩
    · exact h

private theorem occupied_pushPayload (s : ℕ) (w : List α) :
    occupied (pushPayload s w) = occupied (payload s w) := by
  cases w <;> rfl

private theorem mem_occupied_payload {s : ℕ} {w : List α} {p : ℤ} {x : ℕ} :
    (p, x) ∈ occupied (payload s w) ↔
      ∃ a i, w[i]? = some a ∧ p = pos 0 (i + 1) ∧ x = code s a := by
  simp only [occupied, payload, List.filterMap_map, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, i⟩, hi, he⟩
    simp only [Function.comp_apply, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨a, i, List.mem_zipIdx_iff_getElem?.mp hi, he.1.symm, he.2.symm⟩
  · rintro ⟨a, i, hi, rfl, rfl⟩
    exact ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩

private theorem row_append (s : ℕ) (u w : List α) :
    row s (u ++ w) = row s u ∪ translate (pos s u.length) (occupied (payload s w)) := by
  ext ⟨p, x⟩
  simp only [Finset.mem_union, mem_row, translate, Finset.mem_image]
  constructor
  · rintro (he | ⟨a, i, hi, hp, hx⟩)
    · exact Or.inl (Or.inl he)
    by_cases h : i < u.length
    · exact Or.inl (Or.inr ⟨a, i, by simpa [List.getElem?_append_left h] using hi, hp, hx⟩)
    · refine Or.inr ⟨(pos 0 (i - u.length + 1), x), mem_occupied_payload.mpr
        ⟨a, i - u.length, ?_, rfl, hx⟩, ?_⟩
      · simpa [List.getElem?_append_right (by omega : u.length ≤ i)] using hi
      · congr 1
        simp only [pos, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hp ⊢
        omega
  · rintro ((he | ⟨a, i, hi, hp, hx⟩) | ⟨⟨q, y⟩, hm, he⟩)
    · exact Or.inl he
    · have h := (List.getElem?_eq_some_iff.mp hi).1
      exact Or.inr ⟨a, i, by simpa [List.getElem?_append_left h] using hi, hp, hx⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨a, i, hi, rfl, rfl⟩ := mem_occupied_payload.mp hm
      refine Or.inr ⟨a, u.length + i, ?_, ?_, rfl⟩
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hi
      · simp only [pos, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        omega

private def paired (s : ℕ) (u v : List α) : ArrayRep :=
  if s = 0 then tracks u v else tracks v u

private theorem row_mem_paired {s : ℕ} (hs : s ≤ 1) {u v : List α} {p : ℤ} {x : ℕ}
    (hx : x % 2 = s) :
    (p, x) ∈ paired s u v ↔ (p, x) ∈ row s u := by
  by_cases h : s = 0
  · simpa [paired, h] using (row_mem_tracks hs (u := u) (v := v) hx)
  · simpa [paired, h] using (row_mem_tracks hs (u := v) (v := u) hx)

private theorem position_blank_paired {s i : ℕ} (hs : s ≤ 1) {u v : List α}
    (hi : u.length < i) : pos s i ∉ (paired s u v).image Prod.fst := by
  by_cases h : s = 0
  · simpa [paired, h] using (position_blank (u := u) (v := v) hs (i := i) (by simpa [h]))
  · simpa [paired, h] using (position_blank (u := v) (v := u) hs (i := i) (by simpa [h]))

private theorem paired_append {s : ℕ} (hs : s ≤ 1) (u v w : List α) :
    paired s (u ++ w) v = paired s u v ∪ translate (pos s u.length) (occupied (payload s w)) := by
  have hcases : s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [paired, tracks, row_append 0 u w]
    exact Finset.union_right_comm _ _ _
  · simp only [paired, Nat.one_ne_zero, ite_false, tracks, row_append 1 u w]
    exact (Finset.union_assoc _ _ _).symm

private theorem code_parity {s : ℕ} (hs : s ≤ 1) (a : α) : code s a % 2 = s := by
  unfold code
  omega

private theorem mem_anchors [Fintype α] {s x : ℕ} :
    x ∈ anchors α s ↔ x = s ∨ ∃ a : α, x = code s a := by
  simp [anchors, mem_alphabet, eq_comm]

private theorem anchor_parity [Fintype α] {s x : ℕ} (hs : s ≤ 1) (h : x ∈ anchors α s) :
    x % 2 = s := by
  rcases mem_anchors.mp h with rfl | ⟨a, rfl⟩
  · omega
  · exact code_parity hs a

private theorem end_anchor [Fintype α] {s : ℕ} (hs : s ≤ 1) (u v : List α) :
    ∃ x ∈ anchors α s, (pos s u.length, x) ∈ paired s u v := by
  obtain ⟨x, hx, ha⟩ := position_mem (s := s) (w := u) (i := u.length) le_rfl
  have ha' := mem_anchors.mpr ha
  exact ⟨x, ha', (row_mem_paired hs (anchor_parity hs ha')).mpr hx⟩

private theorem push_inserts {s h x : ℕ} {target : Target} {u v w : List α} (hs : s ≤ 1)
    (hx : (pos s u.length, x) ∈ paired s u v) :
    Inserts (push s h target x w).1 (paired s u v) (paired s (u ++ w) v) := by
  refine ⟨⟨_, hx⟩, pos s u.length, ?_, ?_, ?_⟩
  · intro c hc
    obtain rfl : c = (0, some x) := List.mem_singleton.mp hc
    simpa using hx
  · rw [Finset.disjoint_left]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have he : ∃ i : ℕ, q = pos 0 (i + 1) := by
      rcases domain_pushPayload.mp hq with rfl | hq'
      · exact ⟨0, rfl⟩
      · obtain ⟨i, _, rfl⟩ := domain_payload.mp hq'
        exact ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := he
    rw [show pos s u.length + pos 0 (i + 1) = pos s (u.length + (i + 1)) by
      simp [pos, mul_add]; omega]
    exact position_blank_paired hs (by omega)
  · simpa only [push, occupied_pushPayload] using paired_append hs u v w

private theorem push_result {s h x : ℕ} {target : Target} {u v w : List α} {b : ArrayRep}
    (hs : s ≤ 1) (hx : x % 2 = s)
    (hr : Inserts (push s h target x w).1 (paired s u v) b) :
    b = paired s (u ++ w) v := by
  obtain ⟨_, t, hc, hd, hb⟩ := hr
  have hm : (t, x) ∈ paired s u v := by simpa using hc (0, some x) (by simp [push])
  have hn : t + 2 ∉ (paired s u v).image Prod.fst :=
    Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨2, domain_pushPayload.mpr (Or.inl rfl), rfl⟩)
  have ht : ∃ i ≤ u.length, t = pos s i := by
    rcases mem_row.mp ((row_mem_paired hs hx).mp hm) with ⟨hp, _⟩ | ⟨a, i, ha, hp, _⟩
    · exact ⟨0, Nat.zero_le _, by simpa [pos] using hp⟩
    · exact ⟨i + 1, (List.getElem?_eq_some_iff.mp ha).1, hp⟩
  obtain ⟨i, hi, rfl⟩ := ht
  have he : i = u.length := by
    by_contra hi'
    obtain ⟨y, hy, hy'⟩ := position_mem (s := s) (w := u) (i := i + 1) (by omega)
    have hp : y % 2 = s := by
      rcases hy' with rfl | ⟨a, rfl⟩
      · omega
      · exact code_parity hs a
    apply hn
    exact Finset.mem_image.mpr ⟨(pos s (i + 1), y), (row_mem_paired hs hp).mpr hy, by
      simp [pos, mul_add]; omega⟩
  rw [he] at hb
  rw [paired_append hs, hb]
  simp only [push, occupied_pushPayload]

private theorem letter_mem_iff {u v : List α} {s : ℕ} (hs : s ≤ 1) {a : α} {p : ℤ} :
    (p, code s a) ∈ tracks u v ↔
      ∃ i, (if s = 0 then u else v)[i]? = some a ∧ p = pos s (i + 1) := by
  rw [row_mem_tracks hs (code_parity hs a), mem_row]
  constructor
  · rintro (⟨_, h⟩ | ⟨b, i, hi, hp, he⟩)
    · unfold code at h
      omega
    · have hab : encode a = encode b := by unfold code at he; omega
      exact ⟨i, by simpa [encode_injective hab] using hi, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact Or.inr ⟨a, i, hi, hp, rfl⟩

private theorem test_inserts {ctx : List RuleCell} {a b : ArrayRep} :
    Inserts (ctx, []) a b ↔ a.Nonempty ∧ b = a ∧ ∃ t : ℤ,
      ∀ c ∈ ctx, match c.2 with
      | none => t + c.1 ∉ a.image Prod.fst
      | some x => (t + c.1, x) ∈ a := by
  simp only [Inserts, domain, occupied, List.map_nil, List.filterMap_nil, List.toFinset_nil,
    Finset.image_empty, Finset.disjoint_empty_left, true_and, translate, Finset.union_empty]
  tauto

private theorem idle_inserts (h : ℕ) (u v : List α) :
    Inserts (idle h).1 (tracks u v) (tracks u v) := by
  refine test_inserts.mpr ⟨⟨_, origin_mem u v⟩, rfl, 0, ?_⟩
  intro c hc
  obtain rfl : c = (0, some 0) := List.mem_singleton.mp hc
  exact origin_mem u v

private theorem finish_result {a : α} {u v : List α} {b : ArrayRep}
    (h : Inserts (finish a).1 (tracks u v) b) :
    b = tracks u v ∧ u.length = v.length ∧ u ≠ [] := by
  obtain ⟨_, rfl, t, ht⟩ := test_inserts.mp h
  have ht₀ : (t, code 0 a) ∈ tracks u v := by simpa using ht (0, some (code 0 a)) (by simp)
  have ht₁ : (t + 1, code 1 a) ∈ tracks u v := ht (1, some (code 1 a)) (by simp)
  obtain ⟨i, hi, hp⟩ := (letter_mem_iff (by decide : (0 : ℕ) ≤ 1)).mp ht₀
  obtain ⟨j, hj, hq⟩ := (letter_mem_iff (by decide : (1 : ℕ) ≤ 1)).mp ht₁
  have he : i = j := by simp [pos] at hp hq; omega
  subst j
  have hi' : i < u.length := (List.getElem?_eq_some_iff.mp hi).1
  have hj' : i < v.length := (List.getElem?_eq_some_iff.mp hj).1
  have last (s : ℕ) (hs : s ≤ 1) (H : t + ((s : ℤ) + 2) ∉ (tracks u v).image Prod.fst) :
      (if s = 0 then u else v).length ≤ i + 1 := by
    by_contra hn
    obtain ⟨x, hx, _⟩ := position_mem (s := s) (w := if s = 0 then u else v) (i := i + 2) (by omega)
    apply H
    refine Finset.mem_image.mpr ⟨(pos s (i + 2), x), ?_, ?_⟩
    · have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ hx
    · simp [pos] at hp ⊢
      omega
  have h₀ := last 0 (by decide) (ht (2, none) (by simp))
  have h₁ := last 1 (by decide) (ht (3, none) (by simp))
  change u.length ≤ i + 1 at h₀
  change v.length ≤ i + 1 at h₁
  refine ⟨rfl, by omega, ?_⟩
  intro hn
  simp [hn] at hi'

private theorem finish_inserts {u : List α} (hu : u ≠ []) :
    ∃ a : α, Inserts (finish a).1 (tracks u u) (tracks u u) := by
  have hi : u.length - 1 < u.length := by
    have := List.length_pos_iff.mpr hu
    omega
  let a := u[u.length - 1]
  have ha : u[u.length - 1]? = some a := by simp [a, hi]
  refine ⟨a, test_inserts.mpr ⟨⟨_, origin_mem u u⟩, rfl, pos 0 u.length, ?_⟩⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have hl : u.length - 1 + 1 = u.length := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · change (pos 0 u.length + 0, code 0 a) ∈ tracks u u
    exact (letter_mem_iff (by decide : (0 : ℕ) ≤ 1)).mpr
      ⟨u.length - 1, ha, by simp [hl]⟩
  · exact (letter_mem_iff (by decide : (1 : ℕ) ≤ 1)).mpr
      ⟨u.length - 1, ha, by simp [hl, pos]⟩
  · change pos 0 u.length + 2 ∉ _
    rw [show pos 0 u.length + 2 = pos 0 (u.length + 1) by simp [pos, mul_add]]
    exact position_blank (by decide) (by simp)
  · change pos 0 u.length + 3 ∉ _
    rw [show pos 0 u.length + 3 = pos 1 (u.length + 1) by simp [pos, mul_add, add_assoc]]
    exact position_blank (by decide) (by simp)

private theorem reject_inserts {u v : List α} {a b : α} {i : ℕ}
    (ha : u[i]? = some a) (hb : v[i]? = some b) :
    Inserts (reject a b).1 (tracks u v) (tracks u v) := by
  refine test_inserts.mpr ⟨⟨_, origin_mem u v⟩, rfl, pos 0 (i + 1), ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (letter_mem_iff (by decide : (0 : ℕ) ≤ 1)).mpr ⟨i, ha, by simp⟩
  · exact (letter_mem_iff (by decide : (1 : ℕ) ≤ 1)).mpr ⟨i, hb, by simp [pos]⟩

private theorem reject_same {u : List α} {a b : α} {c : ArrayRep}
    (h : Inserts (reject a b).1 (tracks u u) c) : a = b := by
  obtain ⟨_, _, t, ht⟩ := test_inserts.mp h
  have ht₀ : (t, code 0 a) ∈ tracks u u := by simpa using ht (0, some (code 0 a)) (by simp)
  have ht₁ : (t + 1, code 1 b) ∈ tracks u u := ht (1, some (code 1 b)) (by simp)
  obtain ⟨i, hi, hp⟩ := (letter_mem_iff (by decide : (0 : ℕ) ≤ 1)).mp ht₀
  obtain ⟨j, hj, hq⟩ := (letter_mem_iff (by decide : (1 : ℕ) ≤ 1)).mp ht₁
  have he : i = j := by simp [pos] at hp hq; omega
  subst j
  exact Option.some.inj (hi.symm.trans hj)

section Reduction

variable [Fintype α]

private inductive Generated (P : List (Post.Domino α)) : Rule → Prop
  | idleSkin : Generated P (idle 0)
  | finish (a : α) : Generated P (finish a)
  | reject (a b : α) : a ≠ b → Generated P (reject a b)
  | idleChild (d : Post.Domino α) (i : ℕ) : (d, i) ∈ P.zipIdx →
      Generated P (idle (i + 2))
  | pushTop (d : Post.Domino α) (i x : ℕ) : (d, i) ∈ P.zipIdx → x ∈ anchors α 0 →
      Generated P (push 0 0 (some (some (i + 2))) x d.1)
  | pushBottom (d : Post.Domino α) (i x : ℕ) : (d, i) ∈ P.zipIdx → x ∈ anchors α 1 →
      Generated P (push 1 (i + 2) (some none) x d.2)

private theorem mem_rules {P : List (Post.Domino α)} {r : Rule} :
    r ∈ rules P ↔ Generated P r := by
  simp only [rules, finalRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, mem_alphabet, true_and, bne_iff_ne]
  constructor
  · rintro (rfl | (⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩) | ⟨⟨d, i⟩, hi, hr⟩)
    · exact .idleSkin
    · exact .finish a
    · exact .reject a b (fun h ↦ hab (congrArg encode h))
    · simp only [tileRules, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact .idleChild d i hi
      · exact .pushTop d i x hi hx
      · exact .pushBottom d i x hi hx
  · intro h
    cases h with
    | idleSkin => exact Or.inl rfl
    | finish a => exact Or.inr (Or.inl (Or.inl ⟨a, rfl⟩))
    | reject a b h =>
      exact Or.inr (Or.inl (Or.inr ⟨a, b, fun he ↦ h (encode_injective he), rfl⟩))
    | idleChild d i hi => exact Or.inr (Or.inr ⟨(d, i), hi, List.mem_cons_self⟩)
    | pushTop d i x hi hx =>
      refine Or.inr (Or.inr ⟨(d, i), hi, List.mem_cons_of_mem _ ?_⟩)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    | pushBottom d i x hi hx =>
      refine Or.inr (Or.inr ⟨(d, i), hi, List.mem_cons_of_mem _ ?_⟩)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem payload_valid {s : ℕ} (hs : s ≤ 1) (w : List α) :
    ValidCells (bound α) (payload s w) := by
  constructor
  · unfold payload
    rw [List.map_map]
    change (w.zipIdx.map ((fun i : ℕ ↦ pos 0 (i + 1)) ∘ Prod.snd)).Nodup
    rw [← List.map_map, List.zipIdx_map_snd]
    apply (List.nodup_range' _).map
    intro i j h
    simp only [pos, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
    omega
  · simp only [payload, List.mem_map]
    rintro c ⟨⟨a, i⟩, _, rfl⟩ x hx
    have h : code s a = x := by simpa using hx
    rw [← h]
    exact code_lt a hs

private theorem bound_ge : 4 ≤ bound α := by simp [bound]

private theorem push_valid {s h x : ℕ} {target : Target} {w : List α}
    (hs : s ≤ 1) (hx : x ∈ anchors α s) :
    ValidCells (bound α) (push s h target x w).1.1 ∧
      ValidCells (bound α) (push s h target x w).1.2 ∧
      Disjoint (domain (push s h target x w).1.1) (domain (push s h target x w).1.2) ∧
      (occupied (push s h target x w).1.1 ∪ occupied (push s h target x w).1.2).Nonempty := by
  have hx' : x < bound α := by
    rcases mem_anchors.mp hx with rfl | ⟨a, rfl⟩
    · have := bound_ge (α := α)
      omega
    · exact code_lt a hs
  refine ⟨?_, ?_, ?_, ⟨(0, x), Finset.mem_union_left _ (by simp [push, occupied])⟩⟩
  · simp [push, ValidCells, hx']
  · cases w with
    | nil => simp [push, pushPayload, ValidCells]
    | cons a w => exact payload_valid hs (a :: w)
  · rw [Finset.disjoint_left]
    intro p hp hq
    have he : p = 0 := by simpa [push, domain] using hp
    subst p
    rcases domain_pushPayload.mp hq with h | h
    · omega
    · obtain ⟨i, _, hi⟩ := domain_payload.mp h
      simp only [pos, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hi
      omega

private theorem system_wellFormed (P : List (Post.Domino α)) : WellFormed (system P) := by
  have hn := bound_ge (α := α)
  refine ⟨by omega, ?_, ?_, parent_parents _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact List.mem_range.mp hx
  · simp [parents]
  · intro h hh _
    simpa only [parent_parents] using hh
  · simp [length_parents]
  · have h₀ : 0 < bound α := by omega
    have h₁ : 1 < bound α := by omega
    simp [ValidArrayCells, seed, h₀, h₁]
  · intro r hr
    have h₀ : 0 < bound α := by omega
    have hlen : 0 < (parents P.length).length := by simp [length_parents]
    have hlen' : 1 < (parents P.length).length := by simp [length_parents]
    cases mem_rules.mp hr with
    | idleSkin =>
      refine ⟨by simp [idle, ValidCells, h₀], by simp [idle, ValidCells], by simp [idle, domain],
        ⟨(0, 0), by simp [idle, occupied]⟩, hlen, 0, rfl⟩
    | finish a =>
      have ha₀ := code_lt a (s := 0) (by decide)
      have ha₁ := code_lt a (s := 1) (by decide)
      refine ⟨by simp [finish, ValidCells, ha₀, ha₁], by simp [finish, ValidCells],
        by simp [finish, domain], ⟨(0, code 0 a), by simp [finish, occupied]⟩, hlen, 1,
        hlen', by decide, parent_parents _ _, rfl⟩
    | reject a b _ =>
      have ha := code_lt a (s := 0) (by decide)
      have hb := code_lt b (s := 1) (by decide)
      refine ⟨by simp [reject, ValidCells, ha, hb], by simp [reject, ValidCells],
        by simp [reject, domain], ⟨(0, code 0 a), by simp [reject, occupied]⟩, hlen', 1, rfl⟩
    | idleChild d i hi =>
      have hi' := (List.mem_zipIdx' hi).1
      refine ⟨by simp [idle, ValidCells, h₀], by simp [idle, ValidCells], by simp [idle, domain],
        ⟨(0, 0), by simp [idle, occupied]⟩, ?_, i + 2, rfl⟩
      change i + 2 < (parents P.length).length
      rw [length_parents]
      omega
    | pushTop d i x hi hx =>
      have hi' := (List.mem_zipIdx' hi).1
      obtain ⟨h₁, h₂, h₃, h₄⟩ :=
        push_valid (h := 0) (target := some (some (i + 2))) (w := d.1) (by decide) hx
      refine ⟨h₁, h₂, h₃, h₄, hlen, i + 2, ?_, by omega, parent_parents _ _, rfl⟩
      rw [length_parents]
      omega
    | pushBottom d i x hi hx =>
      have hi' := (List.mem_zipIdx' hi).1
      obtain ⟨h₁, h₂, h₃, h₄⟩ :=
        push_valid (h := i + 2) (target := some none) (w := d.2) (by decide) hx
      refine ⟨h₁, h₂, h₃, h₄, ?_, 0, by change i + 2 ≠ 0; omega, (parent_parents _ _).symm⟩
      change i + 2 < (parents P.length).length
      rw [length_parents]
      omega

private theorem system_height (P : List (Post.Domino α)) {k : ℕ} (hk : 1 ≤ k) :
    HeightAtMost k (system P) := by
  intro h _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Function.iterate_succ_apply', parent_parents]

private theorem step_iff {P : List (Post.Domino α)} {c c' : Configuration} :
    Step (system P) c c' ↔ ∃ r, Generated P r ∧ r.2.1 = c.1 ∧
      Inserts r.1 c.2 c'.2 ∧ Routes (parents P.length) c.1 r.2.2 c'.1 := by
  change (∃ r, r ∈ rules P ∧ _) ↔ _
  simp only [mem_rules]

private def skin (s : List (Post.Domino α)) : Configuration :=
  (0, tracks (Post.top s) (Post.bottom s))

private def child (s : List (Post.Domino α)) (d : Post.Domino α) (i : ℕ) : Configuration :=
  (i + 2, tracks (Post.top s ++ d.1) (Post.bottom s))

private def final (s : List (Post.Domino α)) : Configuration := (1, (skin s).2)

omit [Fintype α] in
private theorem skin_nil : skin ([] : List (Post.Domino α)) = (0, seed.toFinset) := by
  simp [skin, tracks, row, seed]

private theorem step_skin_child {P s : List (Post.Domino α)} {d : Post.Domino α} {i : ℕ}
    (hi : (d, i) ∈ P.zipIdx) : Step (system P) (skin s) (child s d i) := by
  obtain ⟨x, hx, ht⟩ := end_anchor (s := 0) (by decide) (Post.top s) (Post.bottom s)
  have hi' := (List.mem_zipIdx' hi).1
  exact step_iff.mpr ⟨_, .pushTop d i x hi hx, rfl, push_inserts (by decide) ht,
    by rw [length_parents]; omega, by omega, parent_parents _ _, rfl⟩

private theorem step_child_skin {P s : List (Post.Domino α)} {d : Post.Domino α} {i : ℕ}
    (hi : (d, i) ∈ P.zipIdx) : Step (system P) (child s d i) (skin (s ++ [d])) := by
  obtain ⟨x, hx, ht⟩ := end_anchor (s := 1) (by decide) (Post.bottom s) (Post.top s ++ d.1)
  refine step_iff.mpr ⟨_, .pushBottom d i x hi hx, rfl, ?_,
    by change i + 2 ≠ 0; omega, (parent_parents _ _).symm⟩
  simpa only [skin, child, paired, Nat.one_ne_zero, ite_false, Post.top_append, Post.bottom_append,
    Post.top_cons, Post.bottom_cons, Post.top_nil, Post.bottom_nil, List.append_nil] using
    (push_inserts (h := i + 2) (target := some none) (w := d.2) (by decide) ht)

private theorem reach_skin {P s : List (Post.Domino α)} (hs : s ⊆ P) :
    ReflTransGen (Step (system P)) (skin ([] : List (Post.Domino α))) (skin s) := by
  induction s using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton s d ih =>
    obtain ⟨hs, hd⟩ := List.append_subset.mp hs
    have hmem : d ∈ P := hd (List.mem_singleton_self d)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have h : (d, i) ∈ P.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
    exact ((ih hs).tail (step_skin_child h)).tail (step_child_skin h)

private theorem step_skin_final {P s : List (Post.Domino α)}
    (he : Post.top s = Post.bottom s) (hn : Post.top s ≠ []) :
    Step (system P) (skin s) (final s) := by
  obtain ⟨a, ha⟩ := finish_inserts hn
  refine step_iff.mpr ⟨_, .finish a, rfl, ?_, ?_, by decide, parent_parents _ _, rfl⟩
  · simpa only [skin, final, ← he] using ha
  · rw [length_parents]
    omega

private theorem halt_final {P s : List (Post.Domino α)} (he : Post.top s = Post.bottom s) :
    ¬∃ c, Step (system P) (final s) c := by
  rintro ⟨c, hc⟩
  obtain ⟨r, hr, hsource, hi, _⟩ := step_iff.mp hc
  cases hr with
  | idleSkin => exact Nat.zero_ne_one hsource
  | finish => exact Nat.zero_ne_one hsource
  | reject a b hn =>
    apply hn
    exact reject_same (by simpa only [final, skin, ← he] using hi)
  | idleChild _ i _ => change i + 2 = 1 at hsource; omega
  | pushTop => exact Nat.zero_ne_one hsource
  | pushBottom _ i _ _ _ => change i + 2 = 1 at hsource; omega

/-- A child records one pending domino. The final membrane requires aligned nonempty endpoints. -/
private inductive Trace (P : List (Post.Domino α)) : Configuration → Prop
  | atSkin (s : List (Post.Domino α)) : s ⊆ P → Trace P (skin s)
  | atChild (s : List (Post.Domino α)) (d : Post.Domino α) (i : ℕ) :
      s ⊆ P → (d, i) ∈ P.zipIdx → Trace P (child s d i)
  | atFinal (s : List (Post.Domino α)) : s ⊆ P →
      (Post.top s).length = (Post.bottom s).length → Post.top s ≠ [] → Trace P (final s)

private theorem trace_step {P : List (Post.Domino α)} {c c' : Configuration}
    (hc : Trace P c) (hstep : Step (system P) c c') : Trace P c' := by
  obtain ⟨r, hr, hsource, hi, ht⟩ := step_iff.mp hstep
  obtain ⟨q, b⟩ := c'
  cases hc with
  | atSkin s hs =>
    cases hr with
    | idleSkin =>
      have hq : q = 0 := ht
      have hb : b = (skin s).2 := (test_inserts.mp hi).2.1
      subst q b
      exact .atSkin s hs
    | finish a =>
      have hq : q = 1 := ht.2.2.2
      obtain ⟨hb, he, hn⟩ := finish_result (b := b) hi
      subst q b
      exact .atFinal s hs he hn
    | reject => exact (Nat.one_ne_zero hsource).elim
    | idleChild _ i _ => change i + 2 = 0 at hsource; omega
    | pushTop d i x hd hx =>
      have hq : q = i + 2 := ht.2.2.2
      have hb : b = (child s d i).2 := push_result (by decide) (anchor_parity (by decide) hx) hi
      subst q b
      exact .atChild s d i hs hd
    | pushBottom _ i _ _ _ => change i + 2 = 0 at hsource; omega
  | atChild s d i hs hd =>
    cases hr with
    | idleSkin => change 0 = i + 2 at hsource; omega
    | finish => change 0 = i + 2 at hsource; omega
    | reject => change 1 = i + 2 at hsource; omega
    | idleChild _ _ _ =>
      have hq : q = i + 2 := ht
      have hb : b = (child s d i).2 := (test_inserts.mp hi).2.1
      subst q b
      exact .atChild s d i hs hd
    | pushTop => change 0 = i + 2 at hsource; omega
    | pushBottom e j x hj hx =>
      change j + 2 = i + 2 at hsource
      have hji : j = i := by omega
      subst j
      have he : d = e := Option.some.inj
        ((List.mem_zipIdx_iff_getElem?.mp hd).symm.trans (List.mem_zipIdx_iff_getElem?.mp hj))
      subst e
      have hq : q = 0 := ht.2.trans (parent_parents _ _)
      have hb : b = (skin (s ++ [d])).2 := by
        have hh := push_result (s := 1) (u := Post.bottom s) (v := Post.top s ++ d.1)
          (by decide) (anchor_parity (by decide) hx) hi
        simpa only [skin, paired, Nat.one_ne_zero, ite_false, Post.top_append, Post.bottom_append,
          Post.top_cons, Post.bottom_cons, Post.top_nil, Post.bottom_nil, List.append_nil] using hh
      subst q b
      exact .atSkin (s ++ [d]) (List.append_subset.mpr
        ⟨hs, by simpa using List.fst_mem_of_mem_zipIdx hd⟩)
  | atFinal s hs he hn =>
    cases hr with
    | idleSkin => exact (Nat.zero_ne_one hsource).elim
    | finish => exact (Nat.zero_ne_one hsource).elim
    | reject =>
      have hq : q = 1 := ht
      have hb : b = (final s).2 := (test_inserts.mp hi).2.1
      subst q b
      exact .atFinal s hs he hn
    | idleChild _ i _ => change i + 2 = 1 at hsource; omega
    | pushTop => exact (Nat.zero_ne_one hsource).elim
    | pushBottom _ i _ _ _ => change i + 2 = 1 at hsource; omega

private theorem trace_halt {P : List (Post.Domino α)} {c : Configuration}
    (hc : Trace P c) (halt : ¬∃ c', Step (system P) c c') : Post.PCP P := by
  cases hc with
  | atSkin s _ =>
    exact False.elim (halt ⟨skin s, step_iff.mpr ⟨_, .idleSkin, rfl, idle_inserts 0 _ _, rfl⟩⟩)
  | atChild s d i _ hd =>
    exact (halt ⟨child s d i, step_iff.mpr
      ⟨_, .idleChild d i hd, rfl, idle_inserts _ _ _, rfl⟩⟩).elim
  | atFinal s hs he hn =>
    refine ⟨s, fun h ↦ hn (by simp [h]), hs, List.ext_getElem? fun i ↦ ?_⟩
    by_cases hi : i < (Post.top s).length
    · have hj : i < (Post.bottom s).length := he ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      congr 1
      by_contra h
      exact halt ⟨final s, step_iff.mpr ⟨_, .reject _ _ h, rfl,
        reject_inserts (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj), rfl⟩⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem tracks_terminal {u v : List α} {c : Cell} (hc : c ∈ tracks u v) :
    c.2 ∈ List.range (bound α) := by
  obtain ⟨p, x⟩ := c
  apply List.mem_range.mpr
  have hb := bound_ge (α := α)
  rcases Finset.mem_union.mp hc with h | h
  · rcases mem_row.mp h with ⟨_, rfl⟩ | ⟨a, _, _, _, rfl⟩
    · omega
    · exact code_lt a (by decide)
  · rcases mem_row.mp h with ⟨_, rfl⟩ | ⟨a, _, _, _, rfl⟩
    · omega
    · exact code_lt a (by decide)

private theorem pcp_of_language {P : List (Post.Domino α)}
    (h : (terminalLanguage (system P)).Nonempty) : Post.PCP P := by
  obtain ⟨_, c, hr, halt, hterm, heq⟩ := h
  change ReflTransGen (Step (system P)) (0, seed.toFinset) c at hr
  rw [← skin_nil (α := α)] at hr
  apply trace_halt _ halt
  clear halt hterm heq
  induction hr with
  | refl => exact .atSkin [] (List.nil_subset _)
  | tail _ h ih => exact trace_step ih h

private theorem language_of_solution {P s : List (Post.Domino α)} (hs : s ⊆ P)
    (he : Post.top s = Post.bottom s) (hn : Post.top s ≠ []) :
    (terminalLanguage (system P)).Nonempty := by
  refine ⟨_, final s, ?_, halt_final he, fun c hc ↦ tracks_terminal hc, rfl⟩
  change ReflTransGen (Step (system P)) (0, seed.toFinset) (final s)
  rw [← skin_nil (α := α)]
  exact (reach_skin hs).tail (step_skin_final he hn)

private theorem pcp_iff_language_or_empty {P : List (Post.Domino α)} :
    Post.PCP P ↔ (([], []) : Post.Domino α) ∈ P ∨ terminalLanguage (system P) ≠ ∅ := by
  constructor
  · rintro ⟨s, hne, hs, he⟩
    by_cases hn : Post.top s = []
    · obtain ⟨d, s', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hb : Post.bottom (d :: s') = [] := he.symm.trans hn
      have h₀ : d.1 = [] := (List.append_eq_nil_iff.mp hn).1
      have h₁ : d.2 = [] := (List.append_eq_nil_iff.mp hb).1
      have hd : d = ([], []) := Prod.ext h₀ h₁
      exact Or.inl (hd ▸ hs d List.mem_cons_self)
    · exact Or.inr (language_of_solution hs he hn).ne_empty
  · rintro (h | h)
    · exact ⟨[([], [])], by simp, by simpa, rfl⟩
    · exact pcp_of_language (Set.nonempty_iff_ne_empty.mpr h)

end Reduction

section Computability

private theorem primrec_zipIdx {β : Type} [Primcodable β] :
    Primrec fun l : List β ↦ l.zipIdx := by
  have hmap : Primrec fun l : List (β × ℕ) ↦ l.map (Prod.map id (· + 1)) :=
    Primrec.list_map Primrec.id ((Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.snd)).comp
      Primrec.snd).to₂
  have hstep : Primrec fun p : β × List β × List (β × ℕ) ↦
      (p.1, 0) :: p.2.2.map (Prod.map id (· + 1)) :=
    Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.const 0))
      (hmap.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const []) (hstep.comp Primrec.snd).to₂).of_eq
    fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons']
    exact congrArg (fun xs ↦ (a, 0) :: xs.map (Prod.map id (· + 1))) ih

private theorem primrec_natCast : Primrec (fun n : ℕ ↦ (n : ℤ)) :=
  Primrec.encode_iff.mp (Primrec.nat_double.of_eq fun _ ↦ rfl)

private theorem primrec_payload (s : ℕ) : Primrec (payload (α := α) s) := by
  have hp : Primrec fun i : ℕ ↦ pos 0 (i + 1) :=
    (primrec_natCast.comp (Primrec.nat_double.comp Primrec.succ)).of_eq fun i ↦ by
      simp [pos]
  have hc : Primrec (code (α := α) s) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_double.comp Primrec.encode)
      (Primrec.const 2)) (Primrec.const s)
  exact Primrec.list_map primrec_zipIdx ((Primrec.pair (hp.comp Primrec.snd)
    (Primrec.option_some.comp (hc.comp Primrec.fst))).comp Primrec.snd).to₂

private theorem primrec_isEmpty {β : Type} [Primcodable β] :
    Primrec (List.isEmpty : List β → Bool) :=
  (Primrec.list_casesOn Primrec.id (Primrec.const true) (Primrec₂.const false)).of_eq
    fun l ↦ by cases l <;> rfl

private theorem primrec_push {β : Type} [Primcodable β] (s : ℕ)
    {h : β → ℕ} {target : β → Target} {x : β → ℕ} {w : β → List α}
    (hh : Primrec h) (ht : Primrec target) (hx : Primrec x) (hw : Primrec w) :
    Primrec fun b ↦ push s (h b) (target b) (x b) (w b) := by
  have hc : Primrec fun b ↦ ([(0, some (x b))] : List RuleCell) :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (Primrec.option_some.comp hx))
      (Primrec.const [])
  have hp : Primrec fun b ↦ pushPayload s (w b) :=
    (Primrec.cond (primrec_isEmpty.comp hw) (Primrec.const [(2, none)])
      ((primrec_payload s).comp hw)).of_eq fun b ↦ by cases w b <;> rfl
  exact Primrec.pair (Primrec.pair hc hp) (Primrec.pair hh ht)

private theorem primrec_tileRules [Fintype α] :
    Primrec fun p : Post.Domino α × ℕ ↦ tileRules p.1 p.2 := by
  have hi : Primrec fun p : (Post.Domino α × ℕ) × ℕ ↦ p.1.2 + 2 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2)
  have ht : Primrec fun p : Post.Domino α × ℕ ↦
      (anchors α 0).map (fun x ↦ push 0 0 (some (some (p.2 + 2))) x p.1.1) :=
    Primrec.list_map (Primrec.const _) (primrec_push 0 (Primrec.const 0)
      (Primrec.option_some.comp (Primrec.option_some.comp hi)) Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂
  have hb : Primrec fun p : Post.Domino α × ℕ ↦
      (anchors α 1).map (fun x ↦ push 1 (p.2 + 2) (some none) x p.1.2) :=
    Primrec.list_map (Primrec.const _) (primrec_push 1 hi (Primrec.const (some none))
      Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to₂
  have hr : Primrec fun p : Post.Domino α × ℕ ↦ idle (p.2 + 2) :=
    Primrec.pair (Primrec.const _) (Primrec.pair
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) (Primrec.const none))
  exact Primrec.list_cons.comp hr (Primrec.list_append.comp ht hb)

private theorem primrec_system [Fintype α] : Primrec (system (α := α)) := by
  have hp : Primrec fun P : List (Post.Domino α) ↦ parents P.length := by
    refine (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.list_length
      (Primrec.const 2))) (Primrec₂.const 0)).of_eq fun P ↦ ?_
    exact List.eq_replicate_iff.mpr ⟨by simp, by simp⟩
  have hr : Primrec (rules (α := α)) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_flatMap primrec_zipIdx (primrec_tileRules.comp Primrec.snd).to₂))
  exact Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _) (Primrec.pair hp
    (Primrec.pair (Primrec.const _) (Primrec.pair hr (Primrec.const _)))))

private theorem tm2Decidable_emptyDomino :
    TM2Decidable fun P : List (Post.Domino α) ↦ (([], []) : Post.Domino α) ∈ P := by
  have hp : Primrec fun d : Post.Domino α ↦ d.1.isEmpty && d.2.isEmpty :=
    Primrec.and.comp (primrec_isEmpty.comp Primrec.fst) (primrec_isEmpty.comp Primrec.snd)
  apply tm2Decidable_iff_computablePred.mpr
  refine ComputablePred.computable_iff.mpr ⟨_, (Primrec.list_any Primrec.id
    (hp.comp Primrec.snd).to₂).to_comp, ?_⟩
  funext P
  apply propext
  simp only [List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff]
  exact ⟨fun h ↦ ⟨([], []), h, rfl, rfl⟩,
    fun ⟨d, hd, h₁, h₂⟩ ↦ (Prod.ext h₁ h₂ : d = ([], [])) ▸ hd⟩

end Computability

/-- **Emptiness of one-dimensional array insertion P systems is undecidable.** For every
height bound `k ≥ 1`, no multi-stack-machine-decidable predicate agrees with terminal-language
emptiness on all well-formed sequential insertion-only systems of height at most `k`.
The input is finite system syntax with its standard primitive recursive encoding; correctness
is required only on valid inputs within the height bound. Arrays are finite maps on `ℤ`
modulo translation, and acceptance requires a terminal array and a halted computation.
The alphabet is nonempty. Rules use the full `((W₁, A₁), (W₂, A₂))` form, including blank
context cells, disjoint domains and `shape(A₁) ∪ shape(A₂) ≠ ∅`; steps require nonempty arrays.
Only `here`, `out` and named `in_h` are modeled, since Lemma 3 uses only named targets.

Source: R. Freund, S. Ivanov, M. Oswald and K. G. Subramanian,
"One-dimensional Array Grammars and P Systems with Array Insertion and Deletion Rules",
EPTCS 128 (2013), pp. 62–75, doi:10.4204/EPTCS.128.14, arXiv:1309.1268v1,
Sections 2–3 and Lemma 3. The abstract and Lemma 3 give insertion-only undecidability;
Corollary 4 states the variant also allowing deletion. Lemma 3 reduces PCP to nonemptiness
using a skin with immediate children. Its undecidable source problem is
`Cslib.Decidability.exists_not_tm2Decidable_pcp`. -/
public theorem arrayInsertionPSystem_emptiness_undecidable (k : ℕ) (hk : 1 ≤ k) :
    ¬∃ p : System → Prop, TM2Decidable p ∧
      ∀ s : System, WellFormed s → HeightAtMost k s → (p s ↔ terminalLanguage s = ∅)
    := by
  rintro ⟨p, hp, hs⟩
  obtain ⟨β, hfin, hprim, hpcp⟩ := exists_not_tm2Decidable_pcp
  let _ : Fintype β := hfin
  let _ : Primcodable β := hprim
  have he : TM2Decidable fun P : List (Post.Domino β) ↦ terminalLanguage (system P) ≠ ∅ :=
    tm2Decidable_of_manyOneReducible
      ⟨system, primrec_system.to_comp, fun P ↦ not_congr
        (hs (system P) (system_wellFormed P) (system_height P hk)).symm⟩ hp.not
  apply hpcp
  exact tm2Decidable_of_manyOneReducible
    ⟨id, Primrec.id.to_comp, fun _ ↦ pcp_iff_language_or_empty⟩ (tm2Decidable_emptyDomino.or he)

end Cslib.Decidability.ArrayInsertionPSystem
