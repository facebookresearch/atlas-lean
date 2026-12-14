/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Range
public import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Zip
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith

/-!
# Pair tables for the minimum weighted vertex removal verifier

Cells, their update by one row of a fragment matrix, and the table of cells over all pairs of
columns. A cell keeps a signed unary counter for the weight of a pair of SNPs.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

/-- An entry is a hole (read as `none`) unless it is `0` or `1`. -/
def hole (e : ℕ) : Bool := decide (2 ≤ e)

/-- Allele of an entry. -/
def allele (e : ℕ) : Bool := decide (e = 1)

/-- The pair condition. -/
def PairOK (P N : ℕ) (hk hl : Bool) : Prop :=
  P + N = 0 ∨ (N < P ∧ hk = hl) ∨ (P < N ∧ hk ≠ hl)

/-! ### Cells -/

abbrev E := Bool × Bool

/-- Classification of an entry numeral: (hole, allele). -/
def cls (e : ℕ) : E := (hole e, allele e)

/-- A table cell: (skip, same, covered, negative, magnitude in unary). -/
abbrev Cell := Bool × Bool × Bool × Bool × List Bool

/-- Value of a signed unary counter. -/
def cval (neg : Bool) (mag : List Bool) : ℤ := if neg then -(mag.length : ℤ) else mag.length

/-- Add or subtract one in a signed unary counter. -/
def bump (up : Bool) (neg : Bool) (mag : List Bool) : Bool × List Bool :=
  if up then
    if neg then (if mag = [] then (false, [true]) else (true, mag.tail)) else (false, true :: mag)
  else
    if neg then (true, true :: mag) else (if mag = [] then (true, [true]) else (false, mag.tail))

theorem cval_bump (up neg : Bool) (mag : List Bool) :
    cval (bump up neg mag).1 (bump up neg mag).2 = cval neg mag + if up then 1 else -1 := by
  rcases mag with _ | ⟨x, t⟩ <;> cases up <;> cases neg <;> simp [bump, cval]; omega

/-- A fresh cell from the removal bit and phase of two columns, and whether they coincide. -/
def mkCell (a b : E) (first : Bool) : Cell := (a.1 || b.1 || first, a.2 == b.2, false, false, [])

/-- Update a cell by the entries of one row at its two columns. -/
def updCell (a b : E) (c : Cell) : Cell :=
  if !a.1 && !b.1 then
    (c.1, c.2.1, true, (bump (a.2 == b.2) c.2.2.2.1 c.2.2.2.2).1,
      (bump (a.2 == b.2) c.2.2.2.1 c.2.2.2.2).2)
  else c

/-- The check of a finished cell. -/
def okCell (c : Cell) : Bool :=
  c.1 || !c.2.2.1 || (!c.2.2.2.1 && !c.2.2.2.2.isEmpty && c.2.1) ||
    (c.2.2.2.1 && !c.2.2.2.2.isEmpty && !c.2.1)

def posE (p : E × E) : Bool := !p.1.1 && !p.2.1 && (p.1.2 == p.2.2)

def negE (p : E × E) : Bool := !p.1.1 && !p.2.1 && (p.1.2 != p.2.2)

def bothE (p : E × E) : Bool := !p.1.1 && !p.2.1

/-- Process the entries of a list of rows at one pair of columns. -/
def foldCell (xs : List (E × E)) (c : Cell) : Cell := xs.foldl (fun c p => updCell p.1 p.2 c) c

theorem foldCell_spec (xs : List (E × E)) (c : Cell) :
    (foldCell xs c).1 = c.1 ∧ (foldCell xs c).2.1 = c.2.1 ∧
      ((foldCell xs c).2.2.1 = true ↔ c.2.2.1 = true ∨ ∃ p ∈ xs, bothE p = true) ∧
      cval (foldCell xs c).2.2.2.1 (foldCell xs c).2.2.2.2 = cval c.2.2.2.1 c.2.2.2.2 +
        ((xs.filter posE).length : ℤ) - (xs.filter negE).length := by
  induction xs generalizing c with
  | nil => simp [foldCell]
  | cons p xs ih =>
    obtain ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := p
    obtain ⟨s, sm, cv, ng, mg⟩ := c
    have ih' := ih (updCell (h1, a1) (h2, a2) (s, sm, cv, ng, mg))
    have hc : foldCell (((h1, a1), (h2, a2)) :: xs) (s, sm, cv, ng, mg) =
        foldCell xs (updCell (h1, a1) (h2, a2) (s, sm, cv, ng, mg)) := rfl
    rw [hc]
    by_cases hb : (!h1 && !h2) = true
    · obtain ⟨rfl, rfl⟩ : h1 = false ∧ h2 = false := by simpa using hb
      have hu : updCell (false, a1) (false, a2) (s, sm, cv, ng, mg) =
          (s, sm, true, (bump (a1 == a2) ng mg).1, (bump (a1 == a2) ng mg).2) := by
        simp [updCell]
      rw [hu] at ih' ⊢
      obtain ⟨i1, i2, i3, i4⟩ := ih'
      refine ⟨i1, i2, ?_, ?_⟩
      · rw [i3]; simp [bothE]
      · rw [i4, cval_bump]
        simp only [List.filter_cons, posE, negE]
        cases a1 <;> cases a2 <;> simp <;> omega
    · have hb' : ¬ (h1 = false ∧ h2 = false) := by simpa using hb
      have hu : updCell (h1, a1) (h2, a2) (s, sm, cv, ng, mg) = (s, sm, cv, ng, mg) := by
        simp [updCell, hb]
      rw [hu] at ih' ⊢
      obtain ⟨i1, i2, i3, i4⟩ := ih'
      refine ⟨i1, i2, ?_, ?_⟩
      · rw [i3]
        have : bothE ((h1, a1), (h2, a2)) = false := by
          cases h1 <;> cases h2 <;> simp_all [bothE]
        simp [this]
      · rw [i4]
        have h1' : posE ((h1, a1), (h2, a2)) = false := by
          cases h1 <;> cases h2 <;> simp_all [posE]
        have h2' : negE ((h1, a1), (h2, a2)) = false := by
          cases h1 <;> cases h2 <;> simp_all [negE]
        simp [h1', h2']

/-! ### The pair enumeration -/

/-- The pairs `(k, l)` with `k ≤ l < n`, in the order of `pairsList`. -/
def pairIdxs : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (List.range (n + 1)).map (fun l => (0, l)) ++
      (pairIdxs n).map (fun p => (p.1 + 1, p.2 + 1))

theorem mem_pairIdxs (n k l : ℕ) : (k, l) ∈ pairIdxs n ↔ k ≤ l ∧ l < n := by
  induction n generalizing k l with
  | zero => simp [pairIdxs]
  | succ n ih =>
    simp only [pairIdxs, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro (⟨l', hl', rfl, rfl⟩ | ⟨k', l', hk', rfl, rfl⟩)
      · omega
      · have := (ih k' l').mp hk'; omega
    · rintro ⟨h1, h2⟩
      rcases k with _ | k
      · exact Or.inl ⟨l, h2, rfl, rfl⟩
      · exact Or.inr ⟨k, l - 1, (ih k (l - 1)).mpr (by omega), by omega, by omega⟩

/-- The pairs of entries of one row `(a, b, a is b's position)`: each entry is paired with itself
and every later entry. -/
def pairsList : List E → List (E × E × Bool)
  | [] => []
  | a :: t => (a, a, true) :: (t.map fun b => (a, b, false)) ++ pairsList t

theorem getD_range_map {α : Type} (t : List α) (d : α) :
    (List.range t.length).map (fun x => t.getD x d) = t := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem map_range_getD {α β : Type} (t : List α) (d : α) (g : α → β) :
    (List.range t.length).map (fun x => g (t.getD x d)) = t.map g := by
  conv_rhs => rw [← getD_range_map t d]
  rw [List.map_map]
  rfl

theorem pairsList_eq (u : List E) :
    pairsList u = (pairIdxs u.length).map
      fun p => (u.getD p.1 (true, false), u.getD p.2 (true, false), decide (p.1 = p.2)) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    rw [pairsList, ih, List.length_cons, pairIdxs, List.map_append, List.range_succ_eq_map,
      List.map_cons]
    simp only [List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ,
      List.map_cons, List.cons_append]
    simp only [List.getD_eq_getElem?_getD, List.cons.injEq]
    refine ⟨by simp, ?_⟩
    congr 1
    · have := map_range_getD t (true, false) (fun b => (a, b, false))
      simp only [List.getD_eq_getElem?_getD] at this
      rw [← this]
      refine List.map_congr_left fun x _ => ?_
      simp

theorem count_bothE (xs : List (E × E)) :
    (xs.filter posE).length + (xs.filter negE).length = (xs.filter bothE).length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := p
    simp only [List.filter_cons, posE, negE, bothE] at ih ⊢
    cases h1 <;> cases h2 <;> cases a1 <;> cases a2 <;> simp <;> omega

theorem okCell_foldCell (xs : List (E × E)) (a b : E) (first : Bool) :
    okCell (foldCell xs (mkCell a b first)) = true ↔
      (a.1 || b.1 || first) = true ∨
        PairOK (xs.filter posE).length (xs.filter negE).length a.2 b.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := foldCell_spec xs (mkCell a b first)
  have hcnt := count_bothE xs
  generalize foldCell xs (mkCell a b first) = c at h1 h2 h3 h4 ⊢
  obtain ⟨s, sm, cv, ng, mg⟩ := c
  simp only [mkCell] at h1 h2 h3 h4
  simp only [okCell, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_true']
  have hcov : cv = true ↔ 0 < (xs.filter posE).length + (xs.filter negE).length := by
    rw [h3, hcnt]
    simp [List.length_pos_iff_exists_mem]
  simp only [cval] at h4
  subst h1 h2
  generalize (xs.filter posE).length = P at *
  generalize (xs.filter negE).length = N at *
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold PairOK
  rcases mg with _ | ⟨x, t⟩ <;> cases ng <;> cases cv <;> cases a2 <;> cases b2 <;>
    cases a1 <;> cases b1 <;> cases first <;> simp at h4 hcov ⊢ <;> omega

/-! ### The table -/

/-- The initial table: one cell for each pair `k ≤ l` of columns. -/
def tab0 (Lh : List E) : List Cell := (pairsList Lh).map fun t => mkCell t.1 t.2.1 t.2.2

/-- Update a table by one row. -/
def rowPass (u : List E) (T : List Cell) : List Cell :=
  List.zipWith (fun t c => updCell t.1 t.2.1 c) (pairsList u) T

/-- The table after all rows. -/
def finalTab (Lh : List E) (rows : List (List E)) : List Cell :=
  rows.foldl (fun T u => rowPass u T) (tab0 Lh)

theorem zipWith_map_same {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ)
    (l : List α) : List.zipWith f (l.map g) (l.map h) = l.map fun a => f (g a) (h a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem foldl_rowPass (m : ℕ) (rows : List (List E)) (hr : ∀ u ∈ rows, u.length = m)
    (T' : ℕ × ℕ → Cell) :
    rows.foldl (fun T u => rowPass u T) ((pairIdxs m).map T') =
      (pairIdxs m).map fun p => foldCell
        (rows.map fun u => (u.getD p.1 (true, false), u.getD p.2 (true, false))) (T' p) := by
  induction rows generalizing T' with
  | nil => simp [foldCell]
  | cons u rows ih =>
    have hu : u.length = m := hr u (List.mem_cons_self ..)
    have hr' : ∀ v ∈ rows, v.length = m := fun v hv => hr v (List.mem_cons_of_mem _ hv)
    simp only [List.foldl_cons]
    have : rowPass u ((pairIdxs m).map T') = (pairIdxs m).map fun p =>
        updCell (u.getD p.1 (true, false)) (u.getD p.2 (true, false)) (T' p) := by
      rw [rowPass, pairsList_eq, hu, zipWith_map_same]
    rw [this, ih hr']
    rfl

theorem finalTab_eq (m : ℕ) (Lh : List E) (rows : List (List E)) (hL : Lh.length = m)
    (hr : ∀ u ∈ rows, u.length = m) :
    finalTab Lh rows = (pairIdxs m).map fun p => foldCell
      (rows.map fun u => (u.getD p.1 (true, false), u.getD p.2 (true, false)))
      (mkCell (Lh.getD p.1 (true, false)) (Lh.getD p.2 (true, false)) (decide (p.1 = p.2))) := by
  unfold finalTab tab0
  rw [pairsList_eq, hL, List.map_map]
  exact foldl_rowPass m rows hr _

theorem getD_zip (Lm hm : List Bool) (k : ℕ) (hk : k < Lm.length) (hk' : k < hm.length) :
    (List.zip Lm hm).getD k (true, false) = (Lm.getD k false, hm.getD k false) := by
  simp [List.getD_eq_getElem?_getD, hk, hk']

theorem cls_getD (r : List ℕ) (k : ℕ) : (r.map cls).getD k (true, false) = cls (r.getD k 2) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : r[k]? <;> simp [cls, hole, allele]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
