/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.PassSound
public import MathlibExt.Combinatorics.FourColor.Reducibility.Matching

/-!
# Completeness of the matching programs

The matching program for `k` local edges has, for every balanced bracket word of length `k`, a
leaf whose chords are those of the word. This is checked by evaluation over the Dyck words of
length `k` (`leafCheck`), and transferred to arbitrary chromograms by dropping `gskip` and
identifying `gpop1` with `gpop0`.

## Main results

* `MetaMathlibExt.FourColor.Kempe.exists_leaf`: if `leafCheck k` holds, every chromogram with
  `k` brackets has a leaf with the same chords up to order.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open GramSymbol

/-- **Local words**: drop the `gskip` symbols of a chromogram and turn `gpop1` into `gpop0`. -/
def localWord (w : Chromogram) : Chromogram :=
  w.filterMap fun s => match s with
    | gskip => none
    | gpop1 => some gpop0
    | s => some s

theorem chordsL_localWord (st : List ℕ) (l : ℕ) (w : Chromogram) :
    chordsL st l (localWord w) = chordsL st l w := by
  induction w generalizing st l with
  | nil => rfl
  | cons s w ih =>
    have e : ∀ t, localWord (t :: w) = (match t with
        | gskip => none
        | gpop1 => some gpop0
        | t => some t).toList ++ localWord w := by
      intro t; cases t <;> rfl
    cases s <;> rcases st with _ | ⟨j, st⟩ <;>
      simp only [e, Option.toList, List.nil_append, List.cons_append, chordsL, ih]

/-- **Dyck words**: the words over `gpush`, `gpop0` of length `r` closing `o` open brackets. -/
def dyckFrom : ℕ → ℕ → List Chromogram
  | o, 0 => if o = 0 then [[]] else []
  | o, r + 1 => (dyckFrom (o + 1) r).map (gpush :: ·) ++
      match o with
      | 0 => []
      | o' + 1 => (dyckFrom o' r).map (gpop0 :: ·)

theorem mem_dyckFrom {st : List ℕ} {l : ℕ} {u : Chromogram} {μ : List (ℕ × ℕ)}
    (hu : ∀ s ∈ u, s = gpush ∨ s = gpop0) (h : chordsL st l u = some μ) :
    u ∈ dyckFrom st.length u.length := by
  induction u generalizing st l μ with
  | nil => cases st <;> simp_all [chordsL, dyckFrom]
  | cons s u ih =>
    have hu' : ∀ s ∈ u, s = gpush ∨ s = gpop0 := fun s hs => hu s (List.mem_cons_of_mem _ hs)
    rcases hu s List.mem_cons_self with rfl | rfl
    · simp only [chordsL] at h
      have := ih hu' h
      simp only [List.length_cons] at this
      simp [dyckFrom, this]
    · rcases st with _ | ⟨j, st⟩
      · simp [chordsL] at h
      · simp only [chordsL, Option.map_eq_some_iff] at h
        obtain ⟨μ', hμ', -⟩ := h
        have := ih hu' hμ'
        simp [dyckFrom, this]

theorem localWord_symbols (w : Chromogram) : ∀ s ∈ localWord w, s = gpush ∨ s = gpop0 := by
  intro s hs
  simp only [localWord, List.mem_filterMap] at hs
  obtain ⟨t, -, ht⟩ := hs
  cases t <;> simp_all

namespace Kempe

/-- Insert a chord into a list sorted by chord start. -/
def insC (c : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [c]
  | d :: l => if c.1 ≤ d.1 then c :: d :: l else d :: insC c l

/-- Sort a chord list by chord start (insertion sort). -/
def sortC : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | c :: l => insC c (sortC l)

theorem perm_insC (c : ℕ × ℕ) (l : List (ℕ × ℕ)) : (insC c l).Perm (c :: l) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    unfold insC
    split_ifs
    · rfl
    · exact (ih.cons d).trans (List.Perm.swap c d l)

theorem perm_sortC (l : List (ℕ × ℕ)) : (sortC l).Perm l := by
  induction l with
  | nil => rfl
  | cons c l ih => exact (perm_insC c _).trans (ih.cons c)

/-- The leaves of the matching program for `k` local edges. -/
def progLeaves (k : ℕ) : List (List (ℕ × ℕ)) := leaves (prog k) [[]] []

/-- **The leaf check**: every Dyck word of length `k` has a leaf of `prog k` with the same chords
up to order. -/
def leafCheck (k : ℕ) : Bool :=
  let L := (progLeaves k).map sortC
  (dyckFrom 0 k).all fun u => match chordsL [] 0 u with
    | some μ => L.contains (sortC μ)
    | none => true

/-- **Complete leaves**: if `leafCheck k` holds, every chromogram `w` with `k` brackets whose
chords are `μ` has a leaf of `prog k` that is a permutation of `μ`. -/
theorem exists_leaf {k : ℕ} (hk : leafCheck k = true) {w : Chromogram} {μ : List (ℕ × ℕ)}
    (hw : (localWord w).length = k) (hμ : chordsL [] 0 w = some μ) :
    ∃ ν ∈ progLeaves k, ν.Perm μ := by
  rw [← chordsL_localWord] at hμ
  have hmem := mem_dyckFrom (localWord_symbols w) hμ
  simp only [List.length_nil, hw] at hmem
  have := List.all_eq_true.mp hk _ hmem
  simp only [hμ, List.contains_iff_mem, List.mem_map] at this
  obtain ⟨ν, hν, he⟩ := this
  refine ⟨ν, hν, ?_⟩
  exact (perm_sortC ν).symm.trans (he ▸ perm_sortC μ)

end Kempe

end MetaMathlibExt.FourColor
