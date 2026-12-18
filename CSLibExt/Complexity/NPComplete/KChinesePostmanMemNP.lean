/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KChinesePostmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.Pigeonhole

/-!
# k-CHINESE POSTMAN belongs to NP

This module proves `kChinesePostman_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KChinesePostman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open ChinesePostmanMixedGraphs (Step stepEnds stepLength)

/-! ### Short closed walks -/

-- The vertex reached after the first `t` steps of `w`: the depot `s` before any step.
private def vtx (i : KChinesePostmanInstance) (w : List Step) (t : ℕ) : ℕ :=
  ((w.take t).getLast?.map fun st => (stepEnds (mixed i) st).2).getD i.2.2.1

private theorem vtx_zero (i : KChinesePostmanInstance) (w : List Step) :
    vtx i w 0 = i.2.2.1 := by
  simp [vtx]

private theorem vtx_succ (i : KChinesePostmanInstance) (w : List Step) {t : ℕ}
    (ht : t < w.length) : vtx i w (t + 1) = (stepEnds (mixed i) w[t]).2 := by
  simp only [vtx, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
    Option.getD_some]

-- In a closed walk from `s`, every step starts where the steps before it end.
private theorem start_eq_vtx {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {t : ℕ} (ht : t < w.length) :
    (stepEnds (mixed i) w[t]).1 = vtx i w t := by
  cases t with
  | zero =>
    rw [vtx_zero]
    exact hw.2.2.1 w[0] (by simp [List.head?_eq_getElem?])
  | succ t =>
    rw [vtx_succ i w (by omega)]
    exact (hw.2.1.getElem t ht).symm

private theorem vtx_length {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) : vtx i w w.length = i.2.2.1 := by
  cases h : w.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at h
    subst h
    rfl
  | some st =>
    simp only [vtx, List.take_length, h, Option.map_some, Option.getD_some]
    exact hw.2.2.2 st h

-- The vertices a closed walk from `s` can visit: `s` and the ends of the edges.
private def verts (i : KChinesePostmanInstance) : Finset ℕ :=
  insert i.2.2.1 ((i.2.1.map fun e => e.1) ++ i.2.1.map fun e => e.2.1).toFinset

private theorem card_verts_le (i : KChinesePostmanInstance) :
    (verts i).card ≤ 2 * i.2.1.length + 1 := by
  have h := List.toFinset_card_le ((i.2.1.map fun e => e.1) ++ i.2.1.map fun e => e.2.1)
  simp only [List.length_append, List.length_map] at h
  have := Finset.card_insert_le i.2.2.1
    ((i.2.1.map fun e => e.1) ++ i.2.1.map fun e => e.2.1).toFinset
  unfold verts
  omega

private theorem end_mem_verts {i : KChinesePostmanInstance} {st : Step} (h1 : st.1 = false)
    (h2 : st.2.1 < i.2.1.length) : (stepEnds (mixed i) st).2 ∈ verts i := by
  obtain ⟨b, j, d⟩ := st
  simp only at h1 h2
  subst h1
  have he : i.2.1.getD j (0, 0, 0) ∈ i.2.1 := by
    rw [List.getD_eq_getElem _ _ h2]
    exact List.getElem_mem h2
  cases d <;> simp only [stepEnds, mixed, Bool.false_eq_true, ↓reduceIte, verts,
    Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_map]
  · exact Or.inr (Or.inl ⟨_, he, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, he, rfl⟩)

private theorem vtx_mem_verts {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {t : ℕ} (ht : t ≤ w.length) : vtx i w t ∈ verts i := by
  cases t with
  | zero => simp [vtx_zero, verts]
  | succ t =>
    rw [vtx_succ i w (by omega)]
    obtain ⟨h1, h2⟩ := hw.1 w[t] (List.getElem_mem _)
    exact end_mem_verts h1 h2

-- The edges that the first `t` steps of `w` traverse.
private def seen (w : List Step) (t : ℕ) : Finset ℕ :=
  ((w.take t).map fun st => st.2.1).toFinset

private theorem seen_mono (w : List Step) {a b : ℕ} (hab : a ≤ b) : seen w a ⊆ seen w b := by
  intro j hj
  simp only [seen, List.mem_toFinset, List.mem_map] at hj ⊢
  obtain ⟨st, hst, rfl⟩ := hj
  exact ⟨st, List.take_subset_take_left w hab hst, rfl⟩

private theorem card_seen_le {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) (t : ℕ) : (seen w t).card ≤ i.2.1.length := by
  have hsub : seen w t ⊆ Finset.range i.2.1.length := by
    intro j hj
    simp only [seen, List.mem_toFinset, List.mem_map] at hj
    obtain ⟨st, hst, rfl⟩ := hj
    exact Finset.mem_range.mpr (hw.1 st (List.mem_of_mem_take hst)).2
  simpa using Finset.card_le_card hsub

-- Removing the steps between two visits of the same vertex leaves a closed walk from `s`.
private theorem isCycleFrom_remove {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {a b : ℕ} (hab : a < b) (hb : b ≤ w.length)
    (hv : vtx i w a = vtx i w b) : IsCycleFrom i (w.take a ++ w.drop b) := by
  refine ⟨fun st hst => ?_, ?_, fun st hst => ?_, fun st hst => ?_⟩
  · rcases List.mem_append.mp hst with h | h
    · exact hw.1 st (List.mem_of_mem_take h)
    · exact hw.1 st (List.mem_of_mem_drop h)
  · refine List.isChain_append.mpr ⟨hw.2.1.take a, hw.2.1.drop b, fun x hx y hy => ?_⟩
    rw [List.getLast?_take] at hx
    rw [List.head?_drop] at hy
    have ha0 : a ≠ 0 := by rintro rfl; simp at hx
    simp only [ha0, ↓reduceIte] at hx
    have hy' : b < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hy
      simp at hy
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [List.getElem?_eq_getElem hy'] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [start_eq_vtx hw hy', ← hv, ← vtx_succ i w (by omega), Nat.sub_add_cancel (by omega)]
  · rw [List.head?_append] at hst
    by_cases ha0 : a = 0
    · subst ha0
      simp only [List.take_zero, List.head?_nil, Option.none_or, List.head?_drop] at hst
      have hy' : b < w.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hst
        simp at hst
      rw [List.getElem?_eq_getElem hy', Option.mem_def, Option.some.injEq] at hst
      subst hst
      rw [start_eq_vtx hw hy', ← hv, vtx_zero]
    · have hh : (w.take a).head? = w.head? := by
        rw [List.head?_take]
        simp [ha0]
      rw [hh] at hst
      cases h : w.head? with
      | none =>
        rw [List.head?_eq_none_iff] at h
        subst h
        simp at hb
        omega
      | some x =>
        rw [h, Option.some_or, Option.mem_def, Option.some.injEq] at hst
        subst hst
        exact hw.2.2.1 _ h
  · rw [List.getLast?_append] at hst
    by_cases hbw : b = w.length
    · subst hbw
      simp only [List.drop_length, List.getLast?_nil, Option.none_or, List.getLast?_take] at hst
      have ha0 : a ≠ 0 := by rintro rfl; simp at hst
      simp only [ha0, ↓reduceIte] at hst
      rw [List.getElem?_eq_getElem (by omega), Option.some_or, Option.mem_def,
        Option.some.injEq] at hst
      subst hst
      rw [← vtx_succ i w (by omega), Nat.sub_add_cancel (by omega), hv, vtx_length hw]
    · have hl : (w.drop b).getLast? = w.getLast? := by
        rw [List.getLast?_drop]
        simp only [ite_eq_right_iff]
        intro h
        omega
      rw [hl] at hst
      cases h : w.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at h
        subst h
        simp at hb
        omega
      | some x =>
        rw [h, Option.some_or, Option.mem_def, Option.some.injEq] at hst
        subst hst
        exact hw.2.2.2 _ h

-- A closed walk with at least `|V'| (m + 1)` steps, `V'` the vertices it can visit and `m` the
-- number of edges, visits some vertex twice with no new edge in between.
private theorem exists_removable {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) (hlen : (verts i).card * (i.2.1.length + 1) ≤ w.length) :
    ∃ a b, a < b ∧ b ≤ w.length ∧ vtx i w a = vtx i w b ∧ seen w b ⊆ seen w a := by
  classical
  have hcard : (verts i ×ˢ Finset.range (i.2.1.length + 1)).card <
      (Finset.range (w.length + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    omega
  have hmaps : Set.MapsTo (fun t => (vtx i w t, (seen w t).card))
      (Finset.range (w.length + 1) : Set ℕ)
      ((verts i ×ˢ Finset.range (i.2.1.length + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro t ht
    simp only [Finset.coe_range, Set.mem_Iio] at ht
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Finset.mem_coe, Set.mem_Iio]
    exact ⟨vtx_mem_verts hw (by omega), Nat.lt_succ_of_le (card_seen_le hw t)⟩
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range, Prod.mk.injEq] at hx hy hf
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · refine ⟨x, y, h, by omega, hf.1, ?_⟩
    rw [Finset.eq_of_subset_of_card_le (seen_mono w h.le) hf.2.symm.le]
  · refine ⟨y, x, h, by omega, hf.1.symm, ?_⟩
    rw [Finset.eq_of_subset_of_card_le (seen_mono w h.le) hf.2.le]

-- Every closed walk from `s` has a sub-walk that is a closed walk from `s` with fewer than
-- `|V'| (m + 1)` steps traversing the same edges.
private theorem exists_short {i : KChinesePostmanInstance} :
    ∀ w : List Step, IsCycleFrom i w → ∃ w', IsCycleFrom i w' ∧ w'.Sublist w ∧
      (∀ st ∈ w, ∃ st' ∈ w', st'.2.1 = st.2.1) ∧
      w'.length < (verts i).card * (i.2.1.length + 1) := by
  intro w
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hw
    by_cases hlen : w.length < (verts i).card * (i.2.1.length + 1)
    · exact ⟨w, hw, List.Sublist.refl w, fun st hst => ⟨st, hst, rfl⟩, hlen⟩
    · obtain ⟨a, b, hab, hb, hv, hs⟩ := exists_removable hw (by omega)
      have hw₁ := isCycleFrom_remove hw hab hb hv
      have hl₁ : (w.take a ++ w.drop b).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      obtain ⟨w', hw', hsub, hcov, hshort⟩ := ih _ hl₁ _ rfl hw₁
      refine ⟨w', hw', hsub.trans ?_, fun st hst => ?_, hshort⟩
      · have h₁ : (w.take a ++ w.drop b).Sublist (w.take a ++ w.drop a) :=
          (List.drop_sublist_drop_left w hab.le).append_left _
        rwa [List.take_append_drop] at h₁
      · rw [← List.take_append_drop b w] at hst
        rcases List.mem_append.mp hst with h | h
        · have hj : st.2.1 ∈ seen w b := by
            simp only [seen, List.mem_toFinset, List.mem_map]
            exact ⟨st, h, rfl⟩
          have hj' := hs hj
          simp only [seen, List.mem_toFinset, List.mem_map] at hj'
          obtain ⟨st'', hst'', he⟩ := hj'
          obtain ⟨st', hst', he'⟩ := hcov st'' (List.mem_append_left _ hst'')
          exact ⟨st', hst', he'.trans he⟩
        · exact hcov st (List.mem_append_right _ h)

/-! ### The check on decoded instances -/

-- A walk of a certificate: its steps, the length of each step, and the slack, the bound minus the
-- sum of the lengths.
private abbrev Walk := List Step × List ℕ × ℕ

-- A certificate: the nonempty walks, and the edge indices `0, …, m - 1` as pairs `(false, j)`.
private abbrev Certificate := List Walk × List (Bool × ℕ)

-- Edge `j`, and `(0, 0, 0)` past the end of the list.
private def edgeAt (i : KChinesePostmanInstance) (j : ℕ) : ℕ × ℕ × ℕ := i.2.1.getD j (0, 0, 0)

-- The start and end vertices of a step, read on the edge it names whatever its first component.
private def ends (i : KChinesePostmanInstance) (st : Step) : ℕ × ℕ :=
  if st.2.2 then ((edgeAt i st.2.1).1, (edgeAt i st.2.1).2.1)
  else ((edgeAt i st.2.1).2.1, (edgeAt i st.2.1).1)

private theorem stepEnds_eq {i : KChinesePostmanInstance} {st : Step} (h : st.1 = false) :
    stepEnds (mixed i) st = ends i st := by
  obtain ⟨b, j, d⟩ := st
  simp only at h
  subst h
  cases d <;> rfl

private theorem stepLength_eq {i : KChinesePostmanInstance} {st : Step} (h : st.1 = false) :
    stepLength (mixed i) st = (edgeAt i st.2.1).2.2 := by
  obtain ⟨b, j, d⟩ := st
  simp only at h
  subst h
  rfl

-- The marker that stands before the first step of a walk and after its last step.
private def mark : Step := (true, 0, false)

-- The step `a` follows the step `b`; `a` is the marker after the last step, `b` the marker before
-- the first one.
private def linkOk (i : KChinesePostmanInstance) (a b : Step) : Bool :=
  if a.1 then b.1 || decide ((ends i b).2 = i.2.2.1)
  else if b.1 then decide ((ends i a).1 = i.2.2.1)
  else decide ((ends i b).2 = (ends i a).1)

private def stepOk (i : KChinesePostmanInstance) (st : Step) : Bool :=
  !st.1 && decide (st.2.1 < i.2.1.length)

private def walkOk (i : KChinesePostmanInstance) (w : Walk) : Bool :=
  w.1.all (stepOk i) &&
    (decide ((w.1 ++ [mark]).length = (mark :: w.1).length) &&
      ((w.1 ++ [mark]).zip (mark :: w.1)).all fun p => linkOk i p.1 p.2) &&
    (decide (w.1.length = w.2.1.length) &&
      (w.1.zip w.2.1).all fun p => decide (p.2 = (edgeAt i p.1.2.1).2.2)) &&
    decide (w.2.1.sum + w.2.2 = i.2.2.2.2)

private def coverOk (i : KChinesePostmanInstance) (W : List Walk) (J : List (Bool × ℕ)) :
    Bool :=
  (decide (i.2.1.length = J.length) && (i.2.1.zip J).all fun _ => true) &&
    J.all (fun j => !j.1 && decide (j.2 < i.2.1.length)) &&
    (decide ((J ++ [(true, 0)]).length = ((true, 0) :: J).length) &&
      ((J ++ [(true, 0)]).zip ((true, 0) :: J)).all fun p =>
        p.1.1 || p.2.1 || decide (p.2.2 < p.1.2)) &&
    J.all fun j => W.any fun w => w.1.any fun st => decide (st.2.1 = j.2)

-- The check of a certificate against a decoded instance.
private def check (i : KChinesePostmanInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1)) &&
    decide (i.2.2.1 < i.1) && decide (0 < i.2.2.2.1) && decide (0 < i.2.2.2.2) &&
    !decide (i.2.2.2.1 < c.1.length) && c.1.all (walkOk i) && coverOk i c.1 c.2

-- After a step `a`, the link checks of the rest of a walk say that it chains on from `a` and
-- ends at `s`.
private theorem links_after (i : KChinesePostmanInstance) :
    ∀ (a : Step) (l : List Step), a.1 = false → (∀ st ∈ l, st.1 = false) →
      ((((l ++ [mark]).zip (a :: l)).all fun p => linkOk i p.1 p.2) = true ↔
        List.IsChain (fun x y => (ends i x).2 = (ends i y).1) (a :: l) ∧
          (ends i ((a :: l).getLast (List.cons_ne_nil _ _))).2 = i.2.2.1)
  | a, [], ha, _ => by simp [linkOk, mark, ha]
  | a, b :: l, ha, hl => by
    have hb : b.1 = false := hl b List.mem_cons_self
    have ih := links_after i b l hb fun st hst => hl st (List.mem_cons_of_mem _ hst)
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih,
      List.isChain_cons_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    simp only [linkOk, hb, ha, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    tauto

-- The link checks of a walk whose steps are not markers say that it is a closed walk from `s`.
private theorem links_iff (i : KChinesePostmanInstance) (l : List Step)
    (hl : ∀ st ∈ l, st.1 = false) :
    ((((l ++ [mark]).zip (mark :: l)).all fun p => linkOk i p.1 p.2) = true) ↔
      List.IsChain (fun x y => (ends i x).2 = (ends i y).1) l ∧
        (∀ st ∈ l.head?, (ends i st).1 = i.2.2.1) ∧
        ∀ st ∈ l.getLast?, (ends i st).2 = i.2.2.1 := by
  cases l with
  | nil => simp [linkOk, mark]
  | cons a l =>
    have ha : a.1 = false := hl a List.mem_cons_self
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      links_after i a l ha fun st hst => hl st (List.mem_cons_of_mem _ hst)]
    simp only [linkOk, ha, mark, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', List.getLast?_eq_some_getLast
        (List.cons_ne_nil a l)]
    tauto

-- Chains of steps that are not markers read the same with `ends` as with `stepEnds`.
private theorem isChain_ends_iff {i : KChinesePostmanInstance} {l : List Step}
    (hl : ∀ st ∈ l, st.1 = false) :
    List.IsChain (fun x y => (ends i x).2 = (ends i y).1) l ↔
      List.IsChain (fun x y => (stepEnds (mixed i) x).2 = (stepEnds (mixed i) y).1) l := by
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  refine forall₂_congr fun t ht => ?_
  rw [stepEnds_eq (hl _ (List.getElem_mem _)), stepEnds_eq (hl _ (List.getElem_mem _))]

-- A passing walk is a closed walk from `s` of length at most `K`.
private theorem walkOk_sound {i : KChinesePostmanInstance} {w : Walk} (h : walkOk i w = true) :
    IsCycleFrom i w.1 ∧ (w.1.map (stepLength (mixed i))).sum ≤ i.2.2.2.2 := by
  obtain ⟨steps, lens, slack⟩ := w
  simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hst, -, hlink⟩, hlen, hzip⟩, hsum⟩ := h
  have hflag : ∀ st ∈ steps, st.1 = false := fun st h' => by
    have := hst st h'
    simp only [stepOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    exact this.1
  have hlinks := (links_iff i steps hflag).mp (List.all_eq_true.mpr hlink)
  refine ⟨⟨fun st h' => ?_, (isChain_ends_iff hflag).mp hlinks.1, fun st h' => ?_,
    fun st h' => ?_⟩, ?_⟩
  · have := hst st h'
    simp only [stepOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    exact this
  · rw [stepEnds_eq (hflag st (List.mem_of_mem_head? h'))]
    exact hlinks.2.1 st h'
  · rw [stepEnds_eq (hflag st (List.mem_of_mem_getLast? h'))]
    exact hlinks.2.2 st h'
  · have hmap : steps.map (stepLength (mixed i)) = lens := by
      rw [List.map_congr_left fun st h' => stepLength_eq (hflag st h')]
      clear hst hlink hsum hflag hlinks
      induction steps generalizing lens with
      | nil => cases lens <;> simp_all
      | cons a steps ih =>
        cases lens with
        | nil => simp at hlen
        | cons b lens =>
          simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
            List.mem_cons, forall_eq_or_imp] at hlen hzip
          simp only [List.map_cons, ih lens hlen hzip.2, hzip.1]
    rw [hmap]
    omega

-- A strictly increasing list of `m` numbers below `m` contains every number below `m`.
private theorem mem_of_increasing {J : List ℕ} {m : ℕ} (hlen : J.length = m)
    (hlt : ∀ j ∈ J, j < m) (hinc : List.IsChain (· < ·) J) {j : ℕ} (hj : j < m) : j ∈ J := by
  have hnd : J.Nodup := hinc.pairwise.nodup
  have hsub : J ⊆ List.range m := fun a ha => List.mem_range.mpr (hlt a ha)
  have hperm := (hnd.subperm hsub).perm_of_length_le (by simp [hlen])
  exact hperm.mem_iff.mpr (List.mem_range.mpr hj)

-- After the index pair `a`, the order checks of the rest of an index list that holds no marker
-- say that the numbers increase from `a` on.
private theorem increasing_after : ∀ (a : Bool × ℕ) (l : List (Bool × ℕ)), a.1 = false →
    (∀ j ∈ l, j.1 = false) →
    ((((l ++ [(true, 0)]).zip (a :: l)).all fun p =>
        p.1.1 || p.2.1 || decide (p.2.2 < p.1.2)) = true ↔
      List.IsChain (· < ·) (a.2 :: l.map Prod.snd))
  | a, [], _, _ => by simp
  | a, b :: l, ha, hl => by
    have hb : b.1 = false := hl b List.mem_cons_self
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      increasing_after b l hb fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons,
      List.isChain_cons_cons]
    simp [ha, hb]

-- The order checks of an index list that holds no marker say that its numbers increase.
private theorem increasing_iff (J : List (Bool × ℕ)) (hJ : ∀ j ∈ J, j.1 = false) :
    ((((J ++ [(true, 0)]).zip ((true, 0) :: J)).all fun p =>
        p.1.1 || p.2.1 || decide (p.2.2 < p.1.2)) = true ↔
      List.IsChain (· < ·) (J.map Prod.snd)) := by
  cases J with
  | nil => simp
  | cons a l =>
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      increasing_after a l (hJ a List.mem_cons_self) fun j hj => hJ j (List.mem_cons_of_mem _ hj)]
    simp

-- A passing certificate gives a well-formed instance with `k` closed walks from `s`, the
-- certificate's walks and empty ones, that cover every edge within the bound.
private theorem check_sound {i : KChinesePostmanInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ KChinesePostmanFeasible i := by
  obtain ⟨n, E, s, k, K⟩ := i
  obtain ⟨W, J⟩ := c
  simp only [check, coverOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hE, hs⟩, hk⟩, hK⟩, hW⟩, hwalks⟩, ⟨⟨⟨hJlen, -⟩, hJ⟩, -, hinc⟩, hcov⟩ := h
  refine ⟨⟨fun e he => by simpa using hE e he, hs, hk, hK⟩, ?_⟩
  have hJflag : ∀ j ∈ J, j.1 = false := fun j hj => (hJ j hj).1
  have hinc' := (increasing_iff J hJflag).mp (List.all_eq_true.mpr hinc)
  refine ⟨W.map Prod.fst ++ List.replicate (k - W.length) [], ?_, fun w hw => ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_map, List.length_replicate]
    omega
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact walkOk_sound (hwalks w' hw')
    · obtain rfl := List.eq_of_mem_replicate hw
      exact ⟨⟨by simp, List.isChain_nil, by simp, by simp⟩, by simp⟩
  · have hjJ : j ∈ J.map Prod.snd := by
      refine mem_of_increasing (by simpa using hJlen.symm) (fun a ha => ?_) hinc' hj
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hJ b hb).2
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hjJ
    have hc := hcov b hb
    simp only [List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w, hw, st, hst, he⟩ := hc
    exact ⟨w.1, List.mem_append_left _ (List.mem_map_of_mem hw), st, hst, he⟩

open Classical in
-- A short closed walk from `s` with the edges of a closed walk `w` from `s`.
private noncomputable def shortOf (i : KChinesePostmanInstance) (w : List Step) : List Step :=
  if h : IsCycleFrom i w then Classical.choose (exists_short w h) else []

private theorem shortOf_spec {i : KChinesePostmanInstance} {w : List Step}
    (h : IsCycleFrom i w) :
    IsCycleFrom i (shortOf i w) ∧ (shortOf i w).Sublist w ∧
      (∀ st ∈ w, ∃ st' ∈ shortOf i w, st'.2.1 = st.2.1) ∧
      (shortOf i w).length < (verts i).card * (i.2.1.length + 1) := by
  simp only [shortOf, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_short w h)

-- The certificate's entry for a closed walk `w` from `s`.
private def walkOf (i : KChinesePostmanInstance) (w : List Step) : Walk :=
  (w, w.map fun st => (edgeAt i st.2.1).2.2,
    i.2.2.2.2 - (w.map fun st => (edgeAt i st.2.1).2.2).sum)

private theorem zip_map_all {f : Step → ℕ} :
    ∀ w : List Step, ((w.zip (w.map f)).all fun p => decide (p.2 = f p.1)) = true
  | [] => rfl
  | a :: w => by simp only [List.map_cons, List.zip_cons_cons, List.all_cons, decide_true,
      Bool.true_and, zip_map_all w]

private theorem walkOk_walkOf {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) (hsum : (w.map (stepLength (mixed i))).sum ≤ i.2.2.2.2) :
    walkOk i (walkOf i w) = true := by
  have hflag : ∀ st ∈ w, st.1 = false := fun st h => (hw.1 st h).1
  have hmap : (w.map fun st => (edgeAt i st.2.1).2.2) = w.map (stepLength (mixed i)) :=
    List.map_congr_left fun st h => (stepLength_eq (hflag st h)).symm
  have hlinks : (((w ++ [mark]).zip (mark :: w)).all fun p => linkOk i p.1 p.2) = true := by
    refine (links_iff i w hflag).mpr ⟨(isChain_ends_iff hflag).mpr hw.2.1, fun st h => ?_,
      fun st h => ?_⟩
    · rw [← stepEnds_eq (hflag st (List.mem_of_mem_head? h))]
      exact hw.2.2.1 st h
    · rw [← stepEnds_eq (hflag st (List.mem_of_mem_getLast? h))]
      exact hw.2.2.2 st h
  have hle : (w.map fun st => (edgeAt i st.2.1).2.2).sum ≤ i.2.2.2.2 := hmap ▸ hsum
  have hsteps : w.all (stepOk i) = true := by
    simp only [List.all_eq_true, stepOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact hw.1
  simp only [walkOf, walkOk, hsteps, hlinks, zip_map_all w, List.length_append, List.length_cons,
    List.length_nil, List.length_map, Nat.add_sub_cancel' hle, decide_true, Bool.and_true]

-- The certificate of `k` closed walks from `s` that cover every edge within the bound: for each
-- edge, a walk that traverses it, made short, without repetitions; and the edge indices.
private noncomputable def certOf (i : KChinesePostmanInstance) (cycles : List (List Step)) :
    Certificate :=
  ((((List.range i.2.1.length).map fun j =>
      if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
        Classical.choose h else 0).dedup.map fun a => walkOf i (shortOf i (cycles.getD a []))),
    (List.range i.2.1.length).map fun j => (false, j))

-- A well-formed instance with `k` closed walks from `s` covering every edge within the bound
-- passes its certificate.
private theorem check_complete {i : KChinesePostmanInstance} (hwf : WellFormed i)
    {cycles : List (List Step)} (hlen : cycles.length = i.2.2.2.1)
    (hcyc : ∀ w ∈ cycles, IsCycleFrom i w ∧ (w.map (stepLength (mixed i))).sum ≤ i.2.2.2.2)
    (hcov : ∀ j < i.2.1.length, ∃ w ∈ cycles, ∃ st ∈ w, st.2.1 = j) :
    check i (certOf i cycles) = true := by
  classical
  obtain ⟨hE, hs, hk, hK⟩ := hwf
  -- For each edge, the index of a walk that traverses it.
  have hex : ∀ j < i.2.1.length, ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j := by
    intro j hj
    obtain ⟨w, hw, st, hst, he⟩ := hcov j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨a, ha, st, hst, he⟩
  set pick : ℕ → ℕ := fun j =>
    if h : ∃ a, ∃ ha : a < cycles.length, ∃ st ∈ cycles[a], st.2.1 = j then
      Classical.choose h else 0 with hpick
  have hpick_spec : ∀ j < i.2.1.length, ∃ ha : pick j < cycles.length,
      ∃ st ∈ cycles[pick j], st.2.1 = j := by
    intro j hj
    simp only [hpick, hex j hj, ↓reduceDIte]
    exact Classical.choose_spec (hex j hj)
  set A := ((List.range i.2.1.length).map pick).dedup with hA
  have hAlt : ∀ a ∈ A, a < cycles.length := by
    intro a ha
    rw [hA, List.mem_dedup, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (hpick_spec j (List.mem_range.mp hj)).1
  have hAlen : A.length ≤ cycles.length := by
    have := ((List.nodup_dedup _).subperm fun a ha => List.mem_range.mpr (hAlt a ha)).length_le
    simpa using this
  -- Each walk of the certificate passes.
  have hwalk : ∀ a ∈ A, walkOk i (walkOf i (shortOf i (cycles.getD a []))) = true := by
    intro a ha
    have hmem : cycles.getD a [] ∈ cycles := by
      rw [List.getD_eq_getElem _ _ (hAlt a ha)]
      exact List.getElem_mem _
    obtain ⟨hcy, hsum⟩ := hcyc _ hmem
    obtain ⟨hsh, hsub, -, -⟩ := shortOf_spec hcy
    exact walkOk_walkOf hsh ((((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _)).trans hsum)
  have hEok : (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hE
  have hWok : ((A.map fun a => walkOf i (shortOf i (cycles.getD a []))).all (walkOk i)) =
      true := by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hwalk a ha
  have hJok : (((List.range i.2.1.length).map fun j => ((false, j) : Bool × ℕ)).all
      fun j => !j.1 && decide (j.2 < i.2.1.length)) = true := by
    simp
  have hflag : ∀ j ∈ (List.range i.2.1.length).map (fun j => ((false, j) : Bool × ℕ)),
      j.1 = false := by
    intro j hj
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp hj
    rfl
  have hinc := (increasing_iff _ hflag).mpr (by
    rw [List.map_map]
    simpa using List.pairwise_lt_range.isChain)
  have hcovok : (((List.range i.2.1.length).map fun j => ((false, j) : Bool × ℕ)).all fun j =>
      (A.map fun a => walkOf i (shortOf i (cycles.getD a []))).any fun w =>
        w.1.any fun st => decide (st.2.1 = j.2)) = true := by
    simp only [List.all_eq_true, List.mem_map, List.any_eq_true, decide_eq_true_eq]
    rintro _ ⟨j', hj', rfl⟩
    have hj'' := List.mem_range.mp hj'
    obtain ⟨hlt, st, hst, he⟩ := hpick_spec j' hj''
    have hmem : pick j' ∈ A := by
      rw [hA, List.mem_dedup]
      exact List.mem_map_of_mem hj'
    have hget : cycles.getD (pick j') [] = cycles[pick j'] := List.getD_eq_getElem _ _ hlt
    obtain ⟨hcy, -⟩ := hcyc _ (List.getElem_mem hlt)
    obtain ⟨-, -, hcover, -⟩ := shortOf_spec hcy
    obtain ⟨st', hst', he'⟩ := hcover st hst
    refine ⟨_, ⟨pick j', hmem, rfl⟩, st', ?_, he'.trans he⟩
    rw [walkOf, hget]
    exact hst'
  simp only [check, certOf, coverOk, ← hpick, ← hA, hEok, hWok, hJok, hinc, hcovok,
    decide_true, List.length_map, List.length_range, List.length_append, List.length_cons,
    List.length_nil, Bool.true_and, Bool.and_true, decide_eq_true hs, decide_eq_true hk,
    decide_eq_true hK]
  rw [Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.mpr fun _ _ => rfl⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  omega

end MetaMathlibExt.Complexity.NPComplete.KChinesePostman
