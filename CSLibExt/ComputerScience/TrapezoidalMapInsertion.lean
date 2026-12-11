/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMap
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Data.Finset.PrefixSet
import Mathlib.Tactic.NormNum
import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapSize


/-!
# Trapezoidal map insertion

`Cslib.Algorithms.Lean.Geometry.insertionPrefix_subset` shows that every insertion
prefix is a subset of the segments, and `Cslib.Algorithms.Lean.Geometry.prefixInput`
builds the trapezoidal input of such a subset, keeping the enclosing rectangle.
`Cslib.Algorithms.Lean.Geometry.insertionFaces` gives their faces, and
`Cslib.Algorithms.Lean.Geometry.newTrapezoids` counts faces created by an insertion.

## Main results

`Cslib.Algorithms.Lean.Geometry.expected_insertion_new_trapezoids_le` bounds the
uniform expected number of newly created faces by an absolute constant. The proof
preserves faces when at most four determining segments remain, double counts
face-deletion incidences, and averages over swaps within each insertion prefix.

## References

D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 8, the lemma that `E[k_i] = O(1)` by backwards analysis,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

open scoped BigOperators
open Set

/-- A prefix of the full segment set is a subset of it. -/
theorem insertionPrefix_subset {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S)
    (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    Finset.prefixSet (fun k => S (σ k)) m ⊆ D.segments := by
  rw [hS]
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨σ k, Finset.mem_univ _, rfl⟩

/-- The trapezoidal input induced by a subset of segments, keeping the same
enclosing rectangle. Ordering, containment, common-endpoint intersections and
distinct endpoint abscissas all persist to subsets. -/
def prefixInput (D : TrapezoidalMapInput)
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments) :
    TrapezoidalMapInput :=
  { segments := T,
    lo := D.lo,
    hi := D.hi,
    width := D.width,
    height := D.height,
    ordered := fun s hs => D.ordered s (hT hs),
    inside := fun s hs => D.inside s (hT hs),
    meet := Set.Pairwise.mono (Finset.coe_subset.mpr hT) D.meet,
    endpoint_inj := Set.InjOn.mono (by
      intro x hx
      obtain ⟨s, hsT, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨s, hT hsT, hxs⟩) D.endpoint_inj }

/-- Faces of the trapezoidal map of a prefix of segments. -/
noncomputable def insertionFaces (D : TrapezoidalMapInput)
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments) :
    Set (Set (ℝ × ℝ)) :=
  (trapezoidalMap (prefixInput D T hT)).val

/-- Number of new trapezoids created by the `(i.val + 1)`-st insertion: faces
present after the first `i.val + 1` segments that were absent after the first
`i.val`. Finiteness follows from `TrapezoidalMapInput.trapezoidalMap_size`. -/
noncomputable def newTrapezoids {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((insertionFaces D (Finset.prefixSet (fun k => S (σ k)) (i.val + 1))
      (insertionPrefix_subset D S hS σ (i.val + 1))) \
    (insertionFaces D (Finset.prefixSet (fun k => S (σ k)) i.val)
      (insertionPrefix_subset D S hS σ i.val))).ncard

private theorem retained_supports_free (D : TrapezoidalMapInput)
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments)
    (F : Set (ℝ × ℝ)) (b t : (ℝ × ℝ) × (ℝ × ℝ)) (l r : ℝ)
    (hF : F = {p | p.1 ∈ Ioo l r ∧
      p.2 ∈ Ioo (lineY b.1 b.2 p.1) (lineY t.1 t.2 p.1)})
    (hfree : F ⊆ D.freeRegion)
    (hb : b ∈ (prefixInput D T hT).supports)
    (ht : t ∈ (prefixInput D T hT).supports)
    (hbs : Icc l r ⊆ Icc b.1.1 b.2.1)
    (hts : Icc l r ⊆ Icc t.1.1 t.2.1) :
    F ⊆ (prefixInput D T hT).freeRegion := by
  intro p hp
  have hpD := (D.mem_freeRegion_iff).mp (hfree hp)
  have hpF := hp
  rw [hF] at hpF
  refine ((prefixInput D T hT).mem_freeRegion_iff).mpr
    ⟨hpD.1, fun s hs => hpD.2.1 s (hT hs), ?_⟩
  intro e he hxe
  obtain ⟨s, hs, hes⟩ := ((prefixInput D T hT).mem_endpoints_iff).mp he
  have heD : e ∈ D.endpoints := D.mem_endpoints_iff.mpr ⟨s, hT hs, hes⟩
  have heR : e ∈ Ioo D.lo.1 D.hi.1 ×ˢ Ioo D.lo.2 D.hi.2 := by
    rcases hes with rfl | rfl
    · exact D.inside s (hT hs) (left_mem_segment ℝ _ _)
    · exact D.inside s (hT hs) (right_mem_segment ℝ _ _)
  have hout : e.2 < lineY b.1 b.2 p.1 ∨ lineY t.1 t.2 p.1 < e.2 := by
    by_contra! hn
    obtain ⟨u, hu, y, hy, huy⟩ := hpD.2.2 e heD hxe
    have hyF : (p.1, y) ∈ F := by
      rw [hF]
      refine ⟨hpF.1, ?_⟩
      rcases le_total p.2 e.2 with h | h
      · rw [min_eq_left h, max_eq_right h] at hy
        exact ⟨hpF.2.1.trans hy.1, hy.2.trans_le hn.2⟩
      · rw [min_eq_right h, max_eq_left h] at hy
        exact ⟨hn.1.trans_lt hy.1, hy.2.trans hpF.2.2⟩
    exact ((D.mem_freeRegion_iff).mp (hfree hyF)).2.1 u hu huy
  classical
  rcases hout with h | h
  · simp only [TrapezoidalMapInput.supports, prefixInput, Finset.mem_insert] at hb
    rcases hb with rfl | rfl | hb
    · simp only [lineY, sub_self, mul_zero, zero_div, add_zero] at h
      exact (h.not_ge heR.2.1.le).elim
    · simp only [lineY, sub_self, mul_zero, zero_div, add_zero] at hpF
      exact (hpF.2.1.not_ge hpD.1.2.2.le).elim
    · refine ⟨b, hb, lineY b.1 b.2 p.1, ?_, ?_⟩
      · rw [min_eq_right (h.trans hpF.2.1).le, max_eq_left (h.trans hpF.2.1).le]
        exact ⟨h, hpF.2.1⟩
      · exact (mem_segment_iff_lineY (D.ordered b (hT hb))).mpr
          ⟨(hbs (Ioo_subset_Icc_self hpF.1)).1, (hbs (Ioo_subset_Icc_self hpF.1)).2, rfl⟩
  · simp only [TrapezoidalMapInput.supports, prefixInput, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · simp only [lineY, sub_self, mul_zero, zero_div, add_zero] at hpF
      exact (hpF.2.2.not_ge hpD.1.2.1.le).elim
    · simp only [lineY, sub_self, mul_zero, zero_div, add_zero] at h
      exact (h.not_ge heR.2.2.le).elim
    · refine ⟨t, ht, lineY t.1 t.2 p.1, ?_, ?_⟩
      · rw [min_eq_left (hpF.2.2.trans h).le, max_eq_right (hpF.2.2.trans h).le]
        exact ⟨hpF.2.2, h⟩
      · exact (mem_segment_iff_lineY (D.ordered t (hT ht))).mpr
          ⟨(hts (Ioo_subset_Icc_self hpF.1)).1, (hts (Ioo_subset_Icc_self hpF.1)).2, rfl⟩

private theorem segment_at_rim_endpoint (D : TrapezoidalMapInput)
    (F : Set (ℝ × ℝ)) (b t : (ℝ × ℝ) × (ℝ × ℝ)) (l r : ℝ) (hlr : l < r)
    (hF : F = {p | p.1 ∈ Ioo l r ∧
      p.2 ∈ Ioo (lineY b.1 b.2 p.1) (lineY t.1 t.2 p.1)})
    (hfree : F ⊆ D.freeRegion) (s : (ℝ × ℝ) × (ℝ × ℝ)) (hs : s ∈ D.segments)
    (q : ℝ × ℝ) (hqs : q ∈ segment ℝ s.1 s.2)
    (hx : q.1 ∈ Icc l r)
    (hy : q.2 ∈ Ioo (lineY b.1 b.2 q.1) (lineY t.1 t.2 q.1)) :
    q = s.1 ∨ q = s.2 := by
  obtain ⟨hql, hqr, hqy⟩ := (mem_segment_iff_lineY (D.ordered s hs)).mp hqs
  by_cases hl : q.1 = s.1.1
  · left
    apply Prod.ext hl
    simpa [hl, lineY] using hqy
  by_cases hr : q.1 = s.2.1
  · right
    apply Prod.ext hr
    rw [hr, lineY] at hqy
    have hd : s.2.1 - s.1.1 ≠ 0 := sub_ne_zero.mpr (D.ordered s hs).ne'
    field_simp [hd] at hqy
    nlinarith
  exfalso
  have hcs (u : (ℝ × ℝ) × (ℝ × ℝ)) : Continuous (lineY u.1 u.2) := by
    unfold lineY
    fun_prop
  let A : Set ℝ := {x | x ∈ Ioo s.1.1 s.2.1 ∧
    lineY s.1 s.2 x ∈ Ioo (lineY b.1 b.2 x) (lineY t.1 t.2 x)}
  have ho : IsOpen A := isOpen_Ioo.inter
    ((isOpen_lt (hcs b) (hcs s)).inter (isOpen_lt (hcs s) (hcs t)))
  have hqA : q.1 ∈ A := ⟨⟨hql.lt_of_ne (Ne.symm hl), hqr.lt_of_ne hr⟩, hqy ▸ hy⟩
  have hqcl : q.1 ∈ closure (Ioo l r) := by
    rw [closure_Ioo hlr.ne]
    exact hx
  obtain ⟨x, hxA, hxF⟩ := mem_closure_iff.mp hqcl A ho hqA
  have hp : (x, lineY s.1 s.2 x) ∈ F := by
    rw [hF]
    exact ⟨hxF, hxA.2⟩
  exact ((D.mem_freeRegion_iff).mp (hfree hp)).2.1 s hs
    ((mem_segment_iff_lineY (D.ordered s hs)).mpr ⟨hxA.1.1.le, hxA.1.2.le, rfl⟩)

private theorem retained_bounds_face (D : TrapezoidalMapInput)
    (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments)
    (F : Set (ℝ × ℝ)) (hFace : F ∈ (trapezoidalMap D).val)
    (hBounds : (prefixInput D T hT).HasTrapezoidalBounds F) :
    F ∈ (trapezoidalMap (prefixInput D T hT)).val := by
  obtain ⟨p, hp, hcomp⟩ := mem_trapezoidalMap_iff.mp hFace
  have hpF : p ∈ F := hcomp ▸ mem_connectedComponentIn hp
  have hfree : F ⊆ D.freeRegion := hcomp ▸ connectedComponentIn_subset _ _
  have hconn : IsPreconnected F := hcomp ▸ isPreconnected_connectedComponentIn
  obtain ⟨b, hb, t, ht, l, r, hlr, hbs, hts, _, hl, hr, _, hF⟩ := hBounds
  have hsub := retained_supports_free D T hT F b t l r hF hfree hb ht hbs hts
  have hc (u : (ℝ × ℝ) × (ℝ × ℝ)) : Continuous (fun q : ℝ × ℝ => lineY u.1 u.2 q.1) := by
    unfold lineY
    fun_prop
  have hopen : IsOpen F := by
    rw [hF]
    exact (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (hc b) continuous_snd).inter (isOpen_lt continuous_snd (hc t)))
  have hcl : closure F ∩ (prefixInput D T hT).freeRegion ⊆ F := by
    intro q hq
    have hqc : q.1 ∈ Icc l r ∧
        q.2 ∈ Icc (lineY b.1 b.2 q.1) (lineY t.1 t.2 q.1) := by
      apply closure_minimal (t := {q : ℝ × ℝ | q.1 ∈ Icc l r ∧
        q.2 ∈ Icc (lineY b.1 b.2 q.1) (lineY t.1 t.2 q.1)}) ?_ ?_ hq.1
      · intro z hz
        rw [hF] at hz
        exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      · exact (isClosed_Icc.preimage continuous_fst).inter
          ((isClosed_le (hc b) continuous_snd).inter (isClosed_le continuous_snd (hc t)))
    have hqfree := ((prefixInput D T hT).mem_freeRegion_iff).mp hq.2
    have havoid (u : (ℝ × ℝ) × (ℝ × ℝ))
        (hu : u ∈ (prefixInput D T hT).supports)
        (hus : Icc l r ⊆ Icc u.1.1 u.2.1) : q.2 ≠ lineY u.1 u.2 q.1 := by
      classical
      simp only [TrapezoidalMapInput.supports, prefixInput, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · simpa [lineY, prefixInput] using hqfree.1.2.1.ne'
      · simpa [lineY, prefixInput] using hqfree.1.2.2.ne
      · intro h
        exact hqfree.2.1 u hu ((mem_segment_iff_lineY (D.ordered u (hT hu))).mpr
          ⟨(hus hqc.1).1, (hus hqc.1).2, h⟩)
    have hy : q.2 ∈ Ioo (lineY b.1 b.2 q.1) (lineY t.1 t.2 q.1) :=
      ⟨hqc.2.1.lt_of_ne (Ne.symm (havoid b hb hbs)), hqc.2.2.lt_of_ne (havoid t ht hts)⟩
    have hno (e : ℝ × ℝ) (he : e ∈ (prefixInput D T hT).endpoints)
        (hxe : q.1 = e.1)
        (hegap : e.2 ∈ Icc (lineY b.1 b.2 q.1) (lineY t.1 t.2 q.1)) : False := by
      obtain ⟨u, hu, y, hyqe, huy⟩ := hqfree.2.2 e he hxe
      have hygap : y ∈ Ioo (lineY b.1 b.2 q.1) (lineY t.1 t.2 q.1) := by
        rcases le_total q.2 e.2 with h | h
        · rw [min_eq_left h, max_eq_right h] at hyqe
          exact ⟨hy.1.trans hyqe.1, hyqe.2.trans_le hegap.2⟩
        · rw [min_eq_right h, max_eq_left h] at hyqe
          exact ⟨hegap.1.trans_lt hyqe.1, hyqe.2.trans hy.2⟩
      have hend := segment_at_rim_endpoint D F b t l r hlr hF hfree u (hT hu)
        (q.1, y) huy hqc.1 hygap
      have hyend : (q.1, y) ∈ D.endpoints :=
        D.mem_endpoints_iff.mpr ⟨u, hT hu, hend⟩
      obtain ⟨v, hv, hev⟩ := ((prefixInput D T hT).mem_endpoints_iff).mp he
      have heD : e ∈ D.endpoints := D.mem_endpoints_iff.mpr ⟨v, hT hv, hev⟩
      have heq := D.endpoint_inj hyend heD hxe
      have hye : y = e.2 := congrArg Prod.snd heq
      rcases le_total q.2 e.2 with h | h
      · rw [max_eq_right h, hye] at hyqe
        exact lt_irrefl _ hyqe.2
      · rw [min_eq_right h, hye] at hyqe
        exact lt_irrefl _ hyqe.1
    have hxl : l < q.1 := by
      apply hqc.1.1.lt_of_ne
      intro h
      rcases hl with hl | ⟨e, he, hxe, heg⟩
      · exact hqfree.1.1.1.ne (hl ▸ h)
      · exact hno e he (h.symm.trans hxe.symm) (h ▸ heg)
    have hxr : q.1 < r := by
      apply hqc.1.2.lt_of_ne
      intro h
      rcases hr with hr | ⟨e, he, hxe, heg⟩
      · exact hqfree.1.1.2.ne (h.trans hr)
      · exact hno e he (h.trans hxe.symm) (h.symm ▸ heg)
    rw [hF]
    exact ⟨⟨hxl, hxr⟩, hy⟩
  refine mem_trapezoidalMap_iff.mpr ⟨p, hsub hpF, ?_⟩
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
      ⟨p, mem_connectedComponentIn (hsub hpF), hpF⟩
    intro q hq
    exact hcl ⟨hq.1, connectedComponentIn_subset _ _ hq.2⟩
  · exact hconn.subset_connectedComponentIn hpF hsub

private theorem retained_rim_source (D : TrapezoidalMapInput)
    (x c : ℝ) (b t : (ℝ × ℝ) × (ℝ × ℝ))
    (hsource : x = c ∨ ∃ e ∈ D.endpoints, e.1 = x ∧
      e.2 ∈ Icc (lineY b.1 b.2 x) (lineY t.1 t.2 x)) :
    ∃ L : Finset ((ℝ × ℝ) × (ℝ × ℝ)), L ⊆ D.segments ∧ L.card ≤ 1 ∧
      ∀ (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments), L ⊆ T →
        x = c ∨ ∃ e ∈ (prefixInput D T hT).endpoints, e.1 = x ∧
          e.2 ∈ Icc (lineY b.1 b.2 x) (lineY t.1 t.2 x) := by
  classical
  rcases hsource with h | ⟨e, he, hxe, heg⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, fun _ _ _ => Or.inl h⟩
  · obtain ⟨s, hs, hes⟩ := D.mem_endpoints_iff.mp he
    refine ⟨{s}, Finset.singleton_subset_iff.mpr hs, by simp, ?_⟩
    intro T hT hL
    exact Or.inr ⟨e, (prefixInput D T hT).mem_endpoints_iff.mpr
      ⟨s, hL (Finset.mem_singleton_self s), hes⟩, hxe, heg⟩

private theorem face_certificate (D : TrapezoidalMapInput) (F : Set (ℝ × ℝ))
    (hFace : F ∈ (trapezoidalMap D).val) :
    ∃ K : Finset ((ℝ × ℝ) × (ℝ × ℝ)), K ⊆ D.segments ∧ K.card ≤ 4 ∧
      ∀ (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hT : T ⊆ D.segments), K ⊆ T →
        F ∈ (trapezoidalMap (prefixInput D T hT)).val := by
  classical
  obtain ⟨b, hb, t, ht, l, r, hlr, hbs, hts, hord, hl, hr, hpos, hF⟩ :=
    (trapezoidalMap D).property F hFace
  obtain ⟨L, hLD, hLcard, hL⟩ := retained_rim_source D l D.lo.1 b t hl
  obtain ⟨R, hRD, hRcard, hR⟩ := retained_rim_source D r D.hi.1 b t hr
  let B : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := {b, t} ∩ D.segments
  have hBD : B ⊆ D.segments := Finset.inter_subset_right
  have hBcard : B.card ≤ 2 := by
    calc
      B.card ≤ ({b, t} : Finset ((ℝ × ℝ) × (ℝ × ℝ))).card :=
        Finset.card_le_card Finset.inter_subset_left
      _ ≤ 2 := by simpa using Finset.card_insert_le b {t}
  refine ⟨B ∪ L ∪ R, Finset.union_subset (Finset.union_subset hBD hLD) hRD, ?_, ?_⟩
  · have h₁ := Finset.card_union_le B L
    have h₂ := Finset.card_union_le (B ∪ L) R
    omega
  · intro T hT hK
    have hBT : B ⊆ T := Finset.Subset.trans
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hK
    have hLT : L ⊆ T := Finset.Subset.trans
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hK
    have hRT : R ⊆ T := Finset.Subset.trans Finset.subset_union_right hK
    have hsupport (u : (ℝ × ℝ) × (ℝ × ℝ)) (hu : u ∈ D.supports)
        (huB : u = b ∨ u = t) : u ∈ (prefixInput D T hT).supports := by
      simp only [TrapezoidalMapInput.supports, Finset.mem_insert] at hu ⊢
      rcases hu with hu | hu | hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (hBT (Finset.mem_inter.mpr
          ⟨by simpa only [Finset.mem_insert, Finset.mem_singleton] using huB, hu⟩)))
    apply retained_bounds_face D T hT F hFace
    exact ⟨b, hsupport b hb (Or.inl rfl), t, hsupport t ht (Or.inr rfl),
      l, r, hlr, hbs, hts, hord, hL T hT hLT, hR T hT hRT, hpos, hF⟩

private theorem deletion_sum_le (D : TrapezoidalMapInput) :
    (∑ s ∈ D.segments,
      (((trapezoidalMap D).val \ insertionFaces D (D.segments.erase s)
        (Finset.erase_subset s D.segments)).ncard)) ≤
      4 * (trapezoidalMap D).val.ncard := by
  classical
  have hfinite := D.ncard_trapezoidalMap_faces_le.1
  let V := hfinite.toFinset
  let old (s : (ℝ × ℝ) × (ℝ × ℝ)) :=
    insertionFaces D (D.segments.erase s) (Finset.erase_subset s D.segments)
  have hcount (s : (ℝ × ℝ) × (ℝ × ℝ)) :
      ((trapezoidalMap D).val \ old s).ncard = (V.filter (fun F => F ∉ old s)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext F
    simp [V]
  have hfiber (F : Set (ℝ × ℝ)) (hF : F ∈ V) :
      (D.segments.filter (fun s => F ∉ old s)).card ≤ 4 := by
    have hFace : F ∈ (trapezoidalMap D).val := by simpa [V] using hF
    obtain ⟨K, hKD, hKcard, hK⟩ := face_certificate D F hFace
    apply (Finset.card_le_card (t := K) ?_).trans hKcard
    intro s hs
    have hn := (Finset.mem_filter.mp hs).2
    by_contra hsK
    apply hn
    exact hK (D.segments.erase s) (Finset.erase_subset s D.segments)
      (fun u hu => Finset.mem_erase.mpr ⟨fun h => hsK (h ▸ hu), hKD hu⟩)
  calc
    _ = ∑ s ∈ D.segments, (V.filter (fun F => F ∉ old s)).card :=
      Finset.sum_congr rfl (fun s _ => hcount s)
    _ = ∑ s ∈ D.segments, ∑ F ∈ V, if F ∉ old s then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ F ∈ V, ∑ s ∈ D.segments, if F ∉ old s then 1 else 0 := Finset.sum_comm
    _ = ∑ F ∈ V, (D.segments.filter (fun s => F ∉ old s)).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ F ∈ V, 4 := Finset.sum_le_sum hfiber
    _ = 4 * (trapezoidalMap D).val.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfinite]
      simp [V, Nat.mul_comm]

private theorem prefix_erase {n : ℕ} (f : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hf : Function.Injective f) (i : Fin n) :
    (Finset.prefixSet f (i.val + 1)).erase (f i) = Finset.prefixSet f i.val := by
  classical
  have hnot : f i ∉ Finset.prefixSet f i.val := by
    intro h
    obtain ⟨j, hj, hji⟩ := (Finset.mem_prefixSet_iff _ _ _).mp h
    exact hj.ne (congrArg Fin.val (hf hji))
  rw [Finset.prefixSet_succ_lt f i.val i.isLt]
  simpa using Finset.erase_insert hnot

private theorem swap_prefix {n : ℕ} (f : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (i j : Fin n) (hj : j.val < i.val + 1) :
    Finset.prefixSet (fun k => f (Equiv.swap i j k)) (i.val + 1) =
      Finset.prefixSet f (i.val + 1) := by
  classical
  have hswap (k : Fin n) : (Equiv.swap i j k).val < i.val + 1 ↔ k.val < i.val + 1 := by
    by_cases hi : k = i
    · subst k
      simp [hj]
    by_cases hkj : k = j
    · subst k
      simp [hj]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hkj]
  ext x
  simp only [Finset.mem_prefixSet_iff]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨Equiv.swap i j k, (hswap k).mpr hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨Equiv.swap i j k, (hswap k).mpr hk, by simpa using hx⟩

private theorem newTrapezoids_swap {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S) (hInj : Function.Injective S)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hj : j.val < i.val + 1) :
    newTrapezoids D S hS (σ * Equiv.swap i j) i =
      ((insertionFaces D (Finset.prefixSet (fun k => S (σ k)) (i.val + 1))
        (insertionPrefix_subset D S hS σ (i.val + 1))) \
        insertionFaces D ((Finset.prefixSet (fun k => S (σ k)) (i.val + 1)).erase (S (σ j)))
          ((Finset.erase_subset _ _).trans
            (insertionPrefix_subset D S hS σ (i.val + 1)))).ncard := by
  classical
  have hinj : Function.Injective (fun k => S ((σ * Equiv.swap i j) k)) :=
    hInj.comp (σ * Equiv.swap i j).injective
  have hprefix : Finset.prefixSet (fun k => S ((σ * Equiv.swap i j) k)) (i.val + 1) =
      Finset.prefixSet (fun k => S (σ k)) (i.val + 1) :=
    swap_prefix (fun k => S (σ k)) i j hj
  have herase := prefix_erase (fun k => S ((σ * Equiv.swap i j) k)) hinj i
  have hvalue : S ((σ * Equiv.swap i j) i) = S (σ j) := by simp
  rw [hprefix, hvalue] at herase
  unfold newTrapezoids
  simp only [hprefix, ← herase]

private theorem prefix_deletion_sum {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S) (hInj : Function.Injective S)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ j ∈ Finset.prefixIdx n (i.val + 1),
      newTrapezoids D S hS (σ * Equiv.swap i j) i) ≤ 16 * (i.val + 1) := by
  classical
  let T := Finset.prefixSet (fun k => S (σ k)) (i.val + 1)
  have hT : T ⊆ D.segments := insertionPrefix_subset D S hS σ (i.val + 1)
  let E := prefixInput D T hT
  have hcard : T.card = i.val + 1 := by
    change ((Finset.prefixIdx n (i.val + 1)).image (fun k => S (σ k))).card = _
    rw [Finset.card_image_of_injective (f := fun k => S (σ k)) _
      (fun a b h => σ.injective (hInj h))]
    simp only [Finset.prefixIdx, Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt i.isLt)]
  have hsum : (∑ j ∈ Finset.prefixIdx n (i.val + 1),
      newTrapezoids D S hS (σ * Equiv.swap i j) i) =
      ∑ s ∈ E.segments, ((trapezoidalMap E).val \ insertionFaces E (E.segments.erase s)
        (Finset.erase_subset s E.segments)).ncard := by
    change _ = ∑ s ∈ T, _
    unfold T Finset.prefixSet
    rw [Finset.sum_image (g := fun k => S (σ k)) (fun _ _ _ _ h => (hInj.comp σ.injective) h)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j.val < i.val + 1 := (Finset.mem_filter.mp hj).2
    rw [newTrapezoids_swap D S hS hInj σ i j hj']
    rfl
  rw [hsum]
  have hdel := deletion_sum_le E
  have hsize := E.ncard_trapezoidalMap_faces_le.2
  have hEcard : E.segments.card = i.val + 1 := hcard
  rw [hEcard] at hsize
  omega

private theorem permutation_sum_le {n : ℕ} (D : TrapezoidalMapInput)
    (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hS : D.segments = Finset.univ.image S) (hInj : Function.Injective S) (i : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), newTrapezoids D S hS σ i) ≤
      16 * Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  let Q := Finset.prefixIdx n (i.val + 1)
  have hQ : Q.card = i.val + 1 := by
    simp only [Q, Finset.prefixIdx, Fin.card_filter_val_lt,
      min_eq_right (Nat.succ_le_of_lt i.isLt)]
  have hperm (j : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), newTrapezoids D S hS (σ * Equiv.swap i j) i) =
        ∑ σ : Equiv.Perm (Fin n), newTrapezoids D S hS σ i := by
    exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (fun _ => rfl)
  have htotal : (i.val + 1) * (∑ σ : Equiv.Perm (Fin n), newTrapezoids D S hS σ i) =
      ∑ σ : Equiv.Perm (Fin n), ∑ j ∈ Q,
        newTrapezoids D S hS (σ * Equiv.swap i j) i := by
    rw [Finset.sum_comm]
    simp only [hperm, Finset.sum_const, nsmul_eq_mul, hQ, Nat.cast_id]
  have hbound := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) =>
    prefix_deletion_sum D S hS hInj σ i)
  rw [← htotal] at hbound
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbound
  have hmul : (i.val + 1) * (∑ σ : Equiv.Perm (Fin n), newTrapezoids D S hS σ i) ≤
      (i.val + 1) * (16 * Fintype.card (Equiv.Perm (Fin n))) := by
    simpa only [Nat.cast_id, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hbound
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos i.val)

/-- **Expected number of trapezoids created by an insertion.** Fix a set `S` of
`n` segments satisfying the trapezoidal map input conditions (nonvertical,
strictly inside a positive-width positive-height rectangle, meeting only at
common endpoints, distinct endpoint abscissas), enumerated injectively by `S`.
Insert them one at a time in an order chosen uniformly at random among all `n!`
orders. For `i : Fin n`, let `k i σ` be the number of new trapezoids created
when the `(i.val + 1)`-st segment is inserted under order `σ`: faces of the map
of the first `i.val + 1` segments absent from the map of the first `i.val`.
Then the expectation of `k i` over the insertion order is `O(1)` for every `i`,
with an absolute constant independent of `n`, the segments and `i`. The
expectation is Mathlib's uniform average `𝔼` over `Equiv.Perm (Fin n)`.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 8, the lemma that `E[k_i] = O(1)` by backwards analysis,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
public theorem expected_insertion_new_trapezoids_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (D : TrapezoidalMapInput)
        (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
        (hS : D.segments = Finset.univ.image S)
        (hInj : Function.Injective S) (i : Fin n),
        (𝔼 σ : Equiv.Perm (Fin n),
          ((newTrapezoids D S hS σ i : ℕ) : ℝ)) ≤ C := ⟨16, by norm_num, fun n D S hS hInj i => by
  have hsum := permutation_sum_le D S hS hInj i
  rw [Finset.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty)
  apply (div_le_iff₀ hcard).mpr
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Finset.card_univ] using
    (Nat.cast_le (α := ℝ)).mpr hsum⟩

end Cslib.Algorithms.Lean.Geometry
