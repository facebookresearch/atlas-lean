/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapInput
public import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Trapezoidal map

For a finite set of nonvertical closed segments strictly inside a positive-width,
positive-height axis-parallel rectangle, assume that intersections of distinct segments are
common endpoints and that distinct endpoints have distinct abscissas. Shoot vertical walls
from each endpoint to the first hit in either direction. The open faces after these cuts are
trapezoids, including triangles when a vertical side collapses. A lower and upper support and
a left and right boundary determine each face.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 8, “Trapezoidal Map”, pp. 53–54, Fig. 46 and the paragraph on four determining entities.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

public section

open Set

namespace Cslib.Algorithms.Lean.Geometry

open TrapezoidalMapInput

local notation "Plane" => ℝ × ℝ
local notation "Seg" => Plane × Plane
local notation "seg[" s "]" => segment ℝ (s : Seg).1 s.2
local notation "Y[" s "]" => lineY (s : Seg).1 s.2
local notation "span[" s "]" => Icc (s : Seg).1.1 s.2.1
local notation "span°[" s "]" => Ioo (s : Seg).1.1 s.2.1
private abbrev bottomSide (D : TrapezoidalMapInput) : Seg := (D.lo, (D.hi.1, D.lo.2))
private abbrev topSide (D : TrapezoidalMapInput) : Seg := ((D.lo.1, D.hi.2), D.hi)
local notation "low[" D "]" => bottomSide D
local notation "high[" D "]" => topSide D

variable {D : TrapezoidalMapInput}

private theorem mem_supports {s : Seg} : s ∈ D.supports ↔
    s = low[D] ∨ s = high[D] ∨ s ∈ D.segments := by
  classical
  simp [TrapezoidalMapInput.supports]

private theorem support_ordered {s : Seg} (hs : s ∈ D.supports) : s.1.1 < s.2.1 := by
  rcases mem_supports.mp hs with rfl | rfl | hs
  · exact D.width
  · exact D.width
  · exact D.ordered s hs

private theorem vertical_point_mem {s : Seg} (hs : s ∈ D.supports) {x : ℝ} (hx : x ∈ span[s]) :
    (x, Y[s] x) ∈ seg[s] :=
  (mem_segment_iff_lineY (support_ordered hs)).2 ⟨hx.1, hx.2, rfl⟩

private theorem low_height (D : TrapezoidalMapInput) (x : ℝ) : Y[low[D]] x = D.lo.2 := by
  simp [lineY]

private theorem high_height (D : TrapezoidalMapInput) (x : ℝ) : Y[high[D]] x = D.hi.2 := by
  simp [lineY]

private theorem endpoint_height {s : Seg} (hs : s ∈ D.supports) {e : Plane}
    (he : e = s.1 ∨ e = s.2) : e.2 = Y[s] e.1 := by
  exact (mem_segment_iff_lineY (support_ordered hs)).mp (show e ∈ seg[s] by
    rcases he with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _) |>.2.2

private theorem support_height_mem {s : Seg} (hs : s ∈ D.supports) {x : ℝ} (hx : x ∈ span[s]) :
    Y[s] x ∈ Icc D.lo.2 D.hi.2 := by
  rcases mem_supports.mp hs with rfl | rfl | hs'
  · rw [low_height]; exact ⟨le_rfl, D.height.le⟩
  · rw [high_height]; exact ⟨D.height.le, le_rfl⟩
  · exact Ioo_subset_Icc_self (D.inside s hs' (vertical_point_mem hs hx)).2

private theorem support_height_ne {s q : Seg} (hs : s ∈ D.supports) (hq : q ∈ D.supports)
    (hne : s ≠ q) {x : ℝ} (hx : x ∈ span°[s]) (hqx : x ∈ span[q]) : Y[s] x ≠ Y[q] x := by
  have hsm := vertical_point_mem hs (Ioo_subset_Icc_self hx)
  have hqm := vertical_point_mem hq hqx
  rcases mem_supports.mp hs with rfl | rfl | hs' <;>
    rcases mem_supports.mp hq with rfl | rfl | hq'
  · exact (hne rfl).elim
  · rw [low_height, high_height]; exact D.height.ne
  · rw [low_height]; exact (D.inside _ hq' hqm).2.1.ne
  · rw [low_height, high_height]; exact D.height.ne'
  · exact (hne rfl).elim
  · rw [high_height]; exact (D.inside _ hq' hqm).2.2.ne'
  · rw [low_height]; exact (D.inside _ hs' hsm).2.1.ne'
  · rw [high_height]; exact (D.inside _ hs' hsm).2.2.ne
  · intro h
    rw [← h] at hqm
    have he := (D.meet hs' hq' hne ⟨hsm, hqm⟩).1
    rcases (show (x, Y[s] x) = s.1 ∨ (x, Y[s] x) = s.2 by simpa using he) with he | he
    · exact hx.1.ne' (congrArg Prod.fst he)
    · exact hx.2.ne (congrArg Prod.fst he)

private theorem continuous_lineHeight (s : Seg) : Continuous Y[s] := by
  unfold lineY
  fun_prop

-- Abscissas where the two supports span the gap and nothing else reaches it, even at its rims.
private def clearGap (D : TrapezoidalMapInput) (b t : Seg) : Set ℝ :=
  {x | x ∈ Ioo D.lo.1 D.hi.1 ∧ x ∈ span°[b] ∧ x ∈ span°[t] ∧ Y[b] x < Y[t] x ∧
    ∀ s ∈ D.supports, s ≠ b → s ≠ t →
      x < s.1.1 ∨ s.2.1 < x ∨ Y[s] x < Y[b] x ∨ Y[t] x < Y[s] x}

private theorem isOpen_clearGap (D : TrapezoidalMapInput) (b t : Seg) :
    IsOpen (clearGap D b t) := by
  classical
  have ho : IsOpen (⋂ s ∈ D.supports.filter (fun s ↦ s ≠ b ∧ s ≠ t),
      (Iio s.1.1 ∪ Ioi s.2.1 ∪ {x | Y[s] x < Y[b] x} ∪ {x | Y[t] x < Y[s] x})) := by
    apply isOpen_biInter_finset
    intro s _
    exact ((isOpen_Iio.union isOpen_Ioi).union
      (isOpen_lt (continuous_lineHeight s) (continuous_lineHeight b))).union
      (isOpen_lt (continuous_lineHeight t) (continuous_lineHeight s))
  convert (isOpen_Ioo (a := D.lo.1) (b := D.hi.1)).inter
    ((isOpen_Ioo (a := b.1.1) (b := b.2.1)).inter ((isOpen_Ioo (a := t.1.1) (b := t.2.1)).inter
      ((isOpen_lt (continuous_lineHeight b) (continuous_lineHeight t)).inter ho))) using 1
  ext x
  simp only [clearGap, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter, mem_union,
    mem_Iio, mem_Ioi, or_assoc, and_imp]

private def strip (J : Set ℝ) (b t : Seg) : Set Plane :=
  {p | p.1 ∈ J ∧ p.2 ∈ Ioo (Y[b] p.1) (Y[t] p.1)}

private theorem isOpen_strip {J : Set ℝ} (hJ : IsOpen J) (b t : Seg) : IsOpen (strip J b t) :=
  (hJ.preimage continuous_fst).inter <|
    (isOpen_lt ((continuous_lineHeight b).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_lineHeight t).comp continuous_fst))

private theorem strip_subset_free {b t : Seg} (hb : b ∈ D.supports) (ht : t ∈ D.supports) :
    strip (clearGap D b t) b t ⊆ D.freeRegion := by
  intro p hp
  obtain ⟨⟨hx, hbx, htx, _, hclear⟩, hl, hu⟩ := hp
  have hbl := support_height_mem hb (Ioo_subset_Icc_self hbx)
  have htl := support_height_mem ht (Ioo_subset_Icc_self htx)
  have hn (s : Seg) (hs : s ∈ D.supports) (hact : p.1 ∈ span[s]) :
      Y[s] p.1 ≤ Y[b] p.1 ∨ Y[t] p.1 ≤ Y[s] p.1 := by
    by_cases hsb : s = b
    · subst s; exact Or.inl le_rfl
    by_cases hst : s = t
    · subst s; exact Or.inr le_rfl
    rcases hclear s hs hsb hst with h | h | h | h
    · exact (h.not_ge hact.1).elim
    · exact (h.not_ge hact.2).elim
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (D.mem_freeRegion_iff).2 ⟨⟨hx, hbl.1.trans_lt hl, hu.trans_le htl.2⟩, ?_, ?_⟩
  · intro s hs hps
    have hss := (mem_supports (D := D)).2 (Or.inr (Or.inr hs))
    obtain ⟨ha, hz, heq⟩ := (mem_segment_iff_lineY (support_ordered hss)).1 hps
    rcases hn s hss ⟨ha, hz⟩ with h | h <;> rw [heq] at hl hu <;> linarith
  · intro e he hxe
    obtain ⟨s, hs, he'⟩ := D.mem_endpoints_iff.1 he
    have hss := (mem_supports (D := D)).2 (Or.inr (Or.inr hs))
    have hact : p.1 ∈ span[s] := by
      rw [hxe]
      rcases he' with rfl | rfl
      · exact ⟨le_rfl, (support_ordered hss).le⟩
      · exact ⟨(support_ordered hss).le, le_rfl⟩
    have hey : e.2 = Y[s] p.1 := by rw [hxe]; exact endpoint_height hss he'
    have hstrict : e.2 < Y[b] p.1 ∨ Y[t] p.1 < e.2 := by
      have hne (u : Seg) (hx : p.1 ∈ span°[u]) : s ≠ u := by
        rintro rfl
        rcases he' with rfl | rfl
        · exact hx.1.ne (by simpa using hxe.symm)
        · exact hx.2.ne (by simpa using hxe)
      rcases hclear s hss (hne b hbx) (hne t htx) with h | h | h | h
      · exact (h.not_ge hact.1).elim
      · exact (h.not_ge hact.2).elim
      · exact Or.inl (hey ▸ h)
      · exact Or.inr (hey ▸ h)
    have heInside : e ∈ Ioo D.lo.1 D.hi.1 ×ˢ Ioo D.lo.2 D.hi.2 := by
      rw [show e = (p.1, Y[s] p.1) from Prod.ext hxe.symm hey]
      exact D.inside s hs (vertical_point_mem hss hact)
    rcases hstrict with h | h
    · have hb' : b ∈ D.segments := by
        rcases mem_supports.mp hb with rfl | rfl | hb'
        · rw [low_height] at h
          exact (h.not_ge heInside.2.1.le).elim
        · rw [high_height] at hl
          exact (hl.not_ge (hu.trans_le htl.2).le).elim
        · exact hb'
      refine ⟨b, hb', Y[b] p.1, ⟨?_, ?_⟩, vertical_point_mem hb (Ioo_subset_Icc_self hbx)⟩
      · simpa [min_eq_right (h.trans hl).le] using h
      · simpa [max_eq_left (h.trans hl).le] using hl
    · have ht' : t ∈ D.segments := by
        rcases mem_supports.mp ht with rfl | rfl | ht'
        · rw [low_height] at hu
          exact (hu.not_ge (hbl.1.trans_lt hl).le).elim
        · rw [high_height] at h
          exact (h.not_ge heInside.2.2.le).elim
        · exact ht'
      refine ⟨t, ht', Y[t] p.1, ⟨?_, ?_⟩, vertical_point_mem ht (Ioo_subset_Icc_self htx)⟩
      · simpa [min_eq_left (hu.trans h).le] using hu
      · simpa [max_eq_right (hu.trans h).le] using h

-- At a free point take the highest active support below and the lowest one above.
private theorem free_in_strip {p : Plane} (hp : p ∈ D.freeRegion) :
    ∃ b ∈ D.supports, ∃ t ∈ D.supports, p ∈ strip (clearGap D b t) b t := by
  classical
  obtain ⟨⟨hx, hy⟩, hseg, hwall⟩ := (D.mem_freeRegion_iff).1 hp
  let below := D.supports.filter (fun s ↦ p.1 ∈ span[s] ∧ Y[s] p.1 < p.2)
  let above := D.supports.filter (fun s ↦ p.1 ∈ span[s] ∧ p.2 < Y[s] p.1)
  have hbelow : below.Nonempty := ⟨low[D], Finset.mem_filter.mpr
    ⟨mem_supports.mpr (Or.inl rfl), Ioo_subset_Icc_self hx, by rw [low_height]; exact hy.1⟩⟩
  have habove : above.Nonempty := ⟨high[D], Finset.mem_filter.mpr
    ⟨mem_supports.mpr (Or.inr (Or.inl rfl)), Ioo_subset_Icc_self hx,
      by rw [high_height]; exact hy.2⟩⟩
  obtain ⟨b, hb, hmax⟩ := below.exists_max_image (fun s ↦ Y[s] p.1) hbelow
  obtain ⟨t, ht, hmin⟩ := above.exists_min_image (fun s ↦ Y[s] p.1) habove
  obtain ⟨hbs, hbx, hby⟩ := Finset.mem_filter.mp hb
  obtain ⟨hts, htx, hty⟩ := Finset.mem_filter.mp ht
  have hnone (s : Seg) (hs : s ∈ D.supports) (ha : p.1 ∈ span[s]) :
      Y[s] p.1 ≤ Y[b] p.1 ∨ Y[t] p.1 ≤ Y[s] p.1 := by
    rcases lt_trichotomy (Y[s] p.1) p.2 with h | h | h
    · exact Or.inl (hmax s (Finset.mem_filter.mpr ⟨hs, ha, h⟩))
    · rcases mem_supports.mp hs with rfl | rfl | hs'
      · rw [low_height] at h; exact (hy.1.ne h).elim
      · rw [high_height] at h; exact (hy.2.ne h.symm).elim
      · exact (hseg s hs' ((mem_segment_iff_lineY (support_ordered hs)).2
          ⟨ha.1, ha.2, h.symm⟩)).elim
    · exact Or.inr (hmin s (Finset.mem_filter.mpr ⟨hs, ha, h⟩))
  have no_endpoint (e : Plane) (he : e ∈ D.endpoints) (heq : p.1 = e.1) :
      e.2 ∉ Icc (Y[b] p.1) (Y[t] p.1) := by
    intro hey
    obtain ⟨s, hs, y, hy', hsy⟩ := hwall e he heq
    have hss := (mem_supports (D := D)).2 (Or.inr (Or.inr hs))
    obtain ⟨h₁, h₂, hyEq⟩ := (mem_segment_iff_lineY (support_ordered hss)).1 hsy
    have hyLt : y < Y[t] p.1 := hy'.2.trans_le (max_le hty.le hey.2)
    have hyGt : Y[b] p.1 < y := (le_min hby.le hey.1).trans_lt hy'.1
    rcases hnone s hss ⟨h₁, h₂⟩ with h | h <;> rw [← hyEq] at h <;> linarith
  have strict (s : Seg) (hs : s ∈ D.supports) (hspan : p.1 ∈ span[s])
      (hy' : Y[s] p.1 ∈ Icc (Y[b] p.1) (Y[t] p.1)) : p.1 ∈ span°[s] := by
    rcases mem_supports.mp hs with rfl | rfl | hs'
    · exact hx
    · exact hx
    have forbid (e : Plane) (he : e = s.1 ∨ e = s.2) (heq : p.1 = e.1) : False := by
      apply no_endpoint e (D.mem_endpoints_iff.2 ⟨s, hs', he⟩) heq
      rwa [endpoint_height hs he, ← heq]
    exact ⟨hspan.1.lt_of_ne (fun h ↦ forbid _ (Or.inl rfl) h.symm),
      hspan.2.lt_of_ne (fun h ↦ forbid _ (Or.inr rfl) h)⟩
  have hbt := hby.trans hty
  have hbx' := strict b hbs hbx ⟨le_rfl, hbt.le⟩
  have htx' := strict t hts htx ⟨hbt.le, le_rfl⟩
  refine ⟨b, hbs, t, hts, ⟨hx, hbx', htx', hbt, ?_⟩, hby, hty⟩
  intro s hs hsb hst
  by_cases h₁ : p.1 < s.1.1
  · exact Or.inl h₁
  by_cases h₂ : s.2.1 < p.1
  · exact Or.inr (Or.inl h₂)
  have ha : p.1 ∈ span[s] := ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩
  rcases hnone s hs ha with h | h
  · exact Or.inr (Or.inr (Or.inl (h.lt_of_ne (support_height_ne hbs hs hsb.symm hbx' ha).symm)))
  · exact Or.inr (Or.inr (Or.inr (h.lt_of_ne (support_height_ne hts hs hst.symm htx' ha))))

private theorem strip_unique {p : Plane} {b t b' t' : Seg}
    (hb : b ∈ D.supports) (ht : t ∈ D.supports) (hb' : b' ∈ D.supports) (ht' : t' ∈ D.supports)
    (hp : p ∈ strip (clearGap D b t) b t) (hp' : p ∈ strip (clearGap D b' t') b' t') :
    b = b' ∧ t = t' := by
  obtain ⟨⟨_, hbx, htx, _, h⟩, hbl, htl⟩ := hp
  obtain ⟨⟨_, hbx', htx', _, h'⟩, hbl', htl'⟩ := hp'
  have hbne : b ≠ t' := fun he ↦ (hbl.trans htl').ne (congrArg (fun s : Seg ↦ Y[s] p.1) he)
  have htne : t ≠ b' := fun he ↦ (hbl'.trans htl).ne' (congrArg (fun s : Seg ↦ Y[s] p.1) he)
  constructor
  · by_contra hn
    rcases h b' hb' (Ne.symm hn) htne.symm with hh | hh | hh | hh <;>
      rcases h' b hb hn hbne with hk | hk | hk | hk <;>
      exact (by linarith [hbx.1, hbx.2, hbx'.1, hbx'.2] : False)
  · by_contra hn
    rcases h t' ht' hbne.symm (Ne.symm hn) with hh | hh | hh | hh <;>
      rcases h' t ht htne hn with hk | hk | hk | hk <;>
      exact (by linarith [htx.1, htx.2, htx'.1, htx'.2] : False)

-- The gap supports are constant on a component, since the open strips are disjoint.
private theorem component_subset_strip {p : Plane} {b t : Seg}
    (hb : b ∈ D.supports) (ht : t ∈ D.supports) (hp : p ∈ strip (clearGap D b t) b t) :
    connectedComponentIn D.freeRegion p ⊆ strip (clearGap D b t) b t := by
  let U := strip (clearGap D b t) b t
  let V := ⋃ (u ∈ D.supports) (v ∈ D.supports) (_ : ¬ (u = b ∧ v = t)),
    strip (clearGap D u v) u v
  have hU : IsOpen U := isOpen_strip (isOpen_clearGap D b t) b t
  have hV : IsOpen V := by
    exact isOpen_iUnion (fun u ↦ isOpen_iUnion (fun _ ↦ isOpen_iUnion (fun v ↦
      isOpen_iUnion (fun _ ↦ isOpen_iUnion (fun _ ↦ isOpen_strip (isOpen_clearGap D u v) u v)))))
  have hd : Disjoint U V := by
    refine disjoint_left.2 fun q hq hv ↦ ?_
    simp only [V, mem_iUnion] at hv
    obtain ⟨u, hu, v, hv, hne, hq'⟩ := hv
    exact hne (strip_unique hu hv hb ht hq' hq)
  have hc : D.freeRegion ⊆ U ∪ V := by
    intro q hq
    obtain ⟨u, hu, v, hv, hq'⟩ := free_in_strip hq
    by_cases he : u = b ∧ v = t
    · obtain ⟨rfl, rfl⟩ := he
      exact Or.inl hq'
    · exact Or.inr (by simpa only [V, mem_iUnion] using ⟨u, hu, v, hv, he, hq'⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hd
    ((connectedComponentIn_subset _ _).trans hc) ⟨p, mem_connectedComponentIn
      (strip_subset_free hb ht hp), hp⟩

-- Over a connected set of clear abscissas the affine strip is connected: it is the
-- continuous image of the product with the open unit interval by vertical interpolation.
private theorem isPreconnected_strip {J : Set ℝ} {b t : Seg} (hJ : IsPreconnected J)
    (hgap : ∀ x ∈ J, Y[b] x < Y[t] x) : IsPreconnected (strip J b t) := by
  let f : Plane → Plane := fun q ↦ (q.1, Y[b] q.1 + q.2 * (Y[t] q.1 - Y[b] q.1))
  have hfb := (continuous_lineHeight b).comp (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  have hft := (continuous_lineHeight t).comp (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  have hf : Continuous f := continuous_fst.prodMk (hfb.add (continuous_snd.mul (hft.sub hfb)))
  have heq : f '' (J ×ˢ Ioo (0 : ℝ) 1) = strip J b t := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, ha, hb'⟩, rfl⟩
      have hd := sub_pos.mpr (hgap p.1 hp)
      exact ⟨hp, by dsimp [f]; nlinarith [mul_pos ha hd],
        by dsimp [f]; nlinarith [mul_pos (sub_pos.mpr hb') hd]⟩
    · rintro ⟨hq, h₁, h₂⟩
      have hd := sub_pos.mpr (hgap q.1 hq)
      refine ⟨(q.1, (q.2 - Y[b] q.1) / (Y[t] q.1 - Y[b] q.1)),
        ⟨hq, div_pos (sub_pos.mpr h₁) hd, (div_lt_one hd).2 (by linarith)⟩, Prod.ext rfl ?_⟩
      dsimp [f]
      rw [div_mul_cancel₀ _ hd.ne']
      ring
  rw [← heq]
  exact (hJ.prod isPreconnected_Ioo).image _ hf.continuousOn

private theorem component_eq_strip {p : Plane} {b t : Seg} (hb : b ∈ D.supports)
    (ht : t ∈ D.supports) (hp : p ∈ strip (clearGap D b t) b t) :
    connectedComponentIn D.freeRegion p =
      strip (connectedComponentIn (clearGap D b t) p.1) b t := by
  let C := connectedComponentIn D.freeRegion p
  let J := connectedComponentIn (clearGap D b t) p.1
  have hC := component_subset_strip hb ht hp
  have hJ : J ⊆ clearGap D b t := connectedComponentIn_subset _ _
  refine Subset.antisymm (fun q hq ↦ ⟨?_, (hC hq).2⟩) ?_
  · have himage : IsPreconnected (Prod.fst '' C) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    exact himage.subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn (strip_subset_free hb ht hp), rfl⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact (hC hz).1) ⟨q, hq, rfl⟩
  · exact (isPreconnected_strip isPreconnected_connectedComponentIn
      (fun x hx ↦ (hJ hx).2.2.2.1)).subset_connectedComponentIn
      ⟨mem_connectedComponentIn hp.1, hp.2⟩ (fun q hq ↦ strip_subset_free hb ht ⟨hJ hq.1, hq.2⟩)

-- At a finite end of such a strip, either a support ends, or a third segment endpoint
-- enters the closed gap. A third segment strictly inside the gap cannot be interior there:
-- by closure it would already block nearby abscissas of the strip.
private theorem gap_boundary {b t : Seg} (hb : b ∈ D.supports) (ht : t ∈ D.supports)
    (hne : b ≠ t) {x : ℝ} (hx : x ∈ closure (clearGap D b t)) (hn : x ∉ clearGap D b t) :
    x = D.lo.1 ∨ x = D.hi.1 ∨
      ∃ e ∈ D.endpoints, e.1 = x ∧ e.2 ∈ Icc (Y[b] x) (Y[t] x) := by
  have hxR : x ∈ Icc D.lo.1 D.hi.1 :=
    closure_minimal (s := clearGap D b t) (fun _ hz ↦ Ioo_subset_Icc_self hz.1) isClosed_Icc hx
  have hbx : x ∈ span[b] :=
    closure_minimal (s := clearGap D b t) (fun _ hz ↦ Ioo_subset_Icc_self hz.2.1) isClosed_Icc hx
  have htx : x ∈ span[t] :=
    closure_minimal (s := clearGap D b t) (fun _ hz ↦ Ioo_subset_Icc_self hz.2.2.1) isClosed_Icc hx
  have hbt : Y[b] x ≤ Y[t] x :=
    closure_minimal (s := clearGap D b t) (t := {z | Y[b] z ≤ Y[t] z}) (fun _ hz ↦ hz.2.2.2.1.le)
      (isClosed_le (continuous_lineHeight b) (continuous_lineHeight t)) hx
  by_cases hL : x = D.lo.1
  · exact Or.inl hL
  by_cases hR : x = D.hi.1
  · exact Or.inr (Or.inl hR)
  have hx' : x ∈ Ioo D.lo.1 D.hi.1 := ⟨hxR.1.lt_of_ne (Ne.symm hL), hxR.2.lt_of_ne hR⟩
  right; right
  by_contra! h
  have halt {s : Seg} (hs : s ∈ D.supports) {e : Plane} (he : e = s.1 ∨ e = s.2)
      (heq : e.1 = x) (hy : Y[s] x ∈ Icc (Y[b] x) (Y[t] x)) : False := by
    rcases mem_supports.mp hs with rfl | rfl | hs'
    · rcases he with rfl | rfl
      · exact hL heq.symm
      · exact hR heq.symm
    · rcases he with rfl | rfl
      · exact hL heq.symm
      · exact hR heq.symm
    · refine h e (D.mem_endpoints_iff.2 ⟨s, hs', he⟩) heq ?_
      rwa [endpoint_height hs he, heq]
  have hbx' : x ∈ span°[b] := ⟨hbx.1.lt_of_ne (fun he ↦ halt hb (Or.inl rfl) he ⟨le_rfl, hbt⟩),
    hbx.2.lt_of_ne (fun he ↦ halt hb (Or.inr rfl) he.symm ⟨le_rfl, hbt⟩)⟩
  have htx' : x ∈ span°[t] := ⟨htx.1.lt_of_ne (fun he ↦ halt ht (Or.inl rfl) he ⟨hbt, le_rfl⟩),
    htx.2.lt_of_ne (fun he ↦ halt ht (Or.inr rfl) he.symm ⟨hbt, le_rfl⟩)⟩
  apply hn
  refine ⟨hx', hbx', htx', hbt.lt_of_ne (support_height_ne hb ht hne hbx' htx), ?_⟩
  intro s hs hsb hst
  have hc : IsClosed (Iic s.1.1 ∪ Ici s.2.1 ∪ {z | Y[s] z ≤ Y[b] z} ∪ {z | Y[t] z ≤ Y[s] z}) :=
    ((isClosed_Iic.union isClosed_Ici).union
      (isClosed_le (continuous_lineHeight s) (continuous_lineHeight b))).union
      (isClosed_le (continuous_lineHeight t) (continuous_lineHeight s))
  have hw (z : ℝ) (hz : z ∈ clearGap D b t) :
      z ∈ Iic s.1.1 ∪ Ici s.2.1 ∪ {z | Y[s] z ≤ Y[b] z} ∪ {z | Y[t] z ≤ Y[s] z} := by
    rcases hz.2.2.2.2 s hs hsb hst with h' | h' | h' | h'
    · exact Or.inl (Or.inl (Or.inl h'.le))
    · exact Or.inl (Or.inl (Or.inr h'.le))
    · exact Or.inl (Or.inr h'.le)
    · exact Or.inr h'.le
  by_cases h₁ : x < s.1.1
  · exact Or.inl h₁
  by_cases h₂ : s.2.1 < x
  · exact Or.inr (Or.inl h₂)
  have hsx : x ∈ span[s] := ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩
  have hnb := (support_height_ne hb hs hsb.symm hbx' hsx).symm
  have hnt := support_height_ne ht hs hst.symm htx' hsx
  rcases closure_minimal hw hc hx with ((hl | hr) | hy) | hy
  · have he := le_antisymm hsx.1 hl
    by_cases h' : Y[s] x ∈ Icc (Y[b] x) (Y[t] x)
    · exact (halt hs (Or.inl rfl) he h').elim
    · exact Or.inr (Or.inr ((not_and_or.mp h').imp lt_of_not_ge lt_of_not_ge))
  · have he := le_antisymm hr hsx.2
    by_cases h' : Y[s] x ∈ Icc (Y[b] x) (Y[t] x)
    · exact (halt hs (Or.inr rfl) he h').elim
    · exact Or.inr (Or.inr ((not_and_or.mp h').imp lt_of_not_ge lt_of_not_ge))
  · exact Or.inr (Or.inr (Or.inl (hy.lt_of_ne hnb)))
  · exact Or.inr (Or.inr (Or.inr (hy.lt_of_ne hnt)))

private theorem component_has_bounds {p : Plane} (hp : p ∈ D.freeRegion) :
    D.HasTrapezoidalBounds (connectedComponentIn D.freeRegion p) := by
  obtain ⟨b, hb, t, ht, hp'⟩ := free_in_strip hp
  let J := connectedComponentIn (clearGap D b t) p.1
  have pJ : p.1 ∈ J := mem_connectedComponentIn hp'.1
  have hJ : J ⊆ clearGap D b t := connectedComponentIn_subset _ _
  have hc : IsConnected J := (isConnected_connectedComponentIn_iff).2 hp'.1
  have ho : IsOpen J := (isOpen_clearGap D b t).connectedComponentIn
  have hl : BddBelow J := ⟨D.lo.1, fun _ hz ↦ (hJ hz).1.1.le⟩
  have hr : BddAbove J := ⟨D.hi.1, fun _ hz ↦ (hJ hz).1.2.le⟩
  let l := sInf J
  let r := sSup J
  have heq : J = Ioo l r := by
    refine Subset.antisymm ?_ (hc.Ioo_csInf_csSup_subset hl hr)
    have hsub : J ⊆ Icc l r := fun z hz ↦ ⟨csInf_le hl hz, le_csSup hr hz⟩
    rw [← interior_Icc, ← ho.interior_eq]
    exact interior_mono hsub
  have hpx : p.1 ∈ Ioo l r := heq ▸ pJ
  have hlr := hpx.1.trans hpx.2
  have hclosed : Icc l r ⊆ closure J := by rw [heq, closure_Ioo hlr.ne]
  have hclosure := hclosed.trans (closure_mono hJ)
  have hbSpan : Icc l r ⊆ span[b] := hclosure.trans
    (closure_minimal (s := clearGap D b t) (fun _ hz ↦ Ioo_subset_Icc_self hz.2.1) isClosed_Icc)
  have htSpan : Icc l r ⊆ span[t] := hclosure.trans
    (closure_minimal (s := clearGap D b t) (fun _ hz ↦ Ioo_subset_Icc_self hz.2.2.1) isClosed_Icc)
  have hle : ∀ x ∈ Icc l r, Y[b] x ≤ Y[t] x := fun _ hx ↦
    closure_minimal (s := clearGap D b t) (t := {z | Y[b] z ≤ Y[t] z}) (fun _ hz ↦ hz.2.2.2.1.le)
      (isClosed_le (continuous_lineHeight b) (continuous_lineHeight t)) (hclosure hx)
  have hbne : b ≠ t := fun he ↦ hp'.2.1.trans hp'.2.2 |>.ne
    (congrArg (fun s : Seg ↦ Y[s] p.1) he)
  have hbad (x : ℝ) (hx : x ∈ Icc l r) (hnot : x ∉ Ioo l r) : x ∉ clearGap D b t := by
    intro hx'
    have hxcl := hclosed hx
    apply hnot
    rw [← heq]
    have hpre : IsPreconnected (insert x J) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hxcl subset_closure)
    exact hpre.subset_connectedComponentIn (subset_insert _ _ pJ)
      (insert_subset hx' hJ) (mem_insert _ _)
  have hleft := gap_boundary hb ht hbne (hclosure ⟨le_rfl, hlr.le⟩)
    (hbad l ⟨le_rfl, hlr.le⟩ (fun h ↦ lt_irrefl _ h.1))
  have hright := gap_boundary hb ht hbne (hclosure ⟨hlr.le, le_rfl⟩)
    (hbad r ⟨hlr.le, le_rfl⟩ (fun h ↦ lt_irrefl _ h.2))
  have hpos : Y[b] l < Y[t] l ∨ Y[b] r < Y[t] r := by
    by_contra! hn
    have heL := le_antisymm (hle l ⟨le_rfl, hlr.le⟩) hn.1
    have heR := le_antisymm (hle r ⟨hlr.le, le_rfl⟩) hn.2
    have hm : (b.2.2 - b.1.2) / (b.2.1 - b.1.1) = (t.2.2 - t.1.2) / (t.2.1 - t.1.1) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hlr.ne')
      rw [← lineY_sub, ← lineY_sub, heL, heR]
    have he : Y[b] p.1 - Y[b] l = Y[t] p.1 - Y[t] l := by rw [lineY_sub, lineY_sub, hm]
    rw [heL, sub_left_inj] at he
    exact (hp'.2.1.trans hp'.2.2).ne he
  refine ⟨b, hb, t, ht, l, r, hlr, hbSpan, htSpan, hle, ?_, ?_, hpos, ?_⟩
  · rcases hleft with h | h | h
    · exact Or.inl h
    · exact (hpx.1.not_ge (h ▸ hp'.1.1.2.le)).elim
    · exact Or.inr h
  · rcases hright with h | h | h
    · exact (hpx.2.not_ge (h ▸ hp'.1.1.1.le)).elim
    · exact Or.inl h
    · exact Or.inr h
  · rw [component_eq_strip hb ht hp', show connectedComponentIn (clearGap D b t) p.1 = J from rfl,
      heq]
    rfl

/-- **Trapezoidal map.** Given finitely many closed nonvertical segments strictly inside a
nondegenerate axis-parallel rectangle, meeting only at common endpoints and with distinct
abscissas for distinct endpoints, cut along the segments and the vertical walls from their
endpoints. Each wall stops at the first hit strictly away from its launch point or at the
rectangle. The faces are the connected components of the remaining open rectangle. Each face
is determined by a lower and upper segment or horizontal rectangle side, and a left and right
endpoint or vertical rectangle side. At most one of the two vertical sides can collapse,
allowing triangular faces. The empty input has only the open rectangle as its face.

See David M. Mount, *CMSC 754: Computational Geometry*, Lecture 8, pp. 53–54, Fig. 46. -/
def trapezoidalMap (D : TrapezoidalMapInput) :
    {faces : Set (Set Plane) // ∀ F ∈ faces, D.HasTrapezoidalBounds F} :=
  ⟨{F | ∃ p ∈ D.freeRegion, connectedComponentIn D.freeRegion p = F}, by
    rintro _ ⟨p, hp, rfl⟩
    exact component_has_bounds hp⟩

/-- **Face membership in the trapezoidal map.** A face is exactly the component of a free point,
so it is nonempty and excludes segments, walls and the bounding rectangle's sides. -/
theorem mem_trapezoidalMap_iff {F : Set Plane} :
    F ∈ (trapezoidalMap D).val ↔ ∃ p ∈ D.freeRegion, connectedComponentIn D.freeRegion p = F :=
  Iff.rfl

end Cslib.Algorithms.Lean.Geometry
