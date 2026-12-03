/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapSize
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.NormNum

/-!
# Trapezoidal map tests

The empty box has one face. A horizontal segment with free endpoints yields four rectangles.
A horizontal and a rising segment with a common left endpoint yield a triangular face. Its right
wall stops at the rising segment; above that hit, the wall's vertical line is free again.
-/

open Set

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => ℝ × ℝ
local notation "Rect[" a "," b "," c "," d "]" => Set.prod (Ioo (a : ℝ) b) (Ioo (c : ℝ) d)

private theorem mem_rect {p : Plane} {a b c d : ℝ} :
    p ∈ Rect[a, b, c, d] ↔ (a < p.1 ∧ p.1 < b) ∧ (c < p.2 ∧ p.2 < d) :=
  Iff.rfl

private theorem horizontal_segment {l r h : ℝ} (hlr : l ≤ r) :
    segment ℝ (l, h) (r, h) = Icc l r ×ˢ {h} := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc hlr]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩

private theorem diagonal_segment {l r : ℝ} (hlr : l ≤ r) {p : Plane} :
    p ∈ segment ℝ (l, l) (r, r) ↔ p.1 ∈ Icc l r ∧ p.2 = p.1 := by
  let f : ℝ →ₗ[ℝ] Plane := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod LinearMap.id
  have he := image_segment ℝ f.toAffineMap l r
  change (fun x ↦ (x, x)) '' segment ℝ l r = segment ℝ (l, l) (r, r) at he
  rw [← he, segment_eq_Icc hlr]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩

private def emptyInput : TrapezoidalMapInput where
  segments := ∅
  lo := (0, 0)
  hi := (4, 4)
  width := by norm_num
  height := by norm_num
  ordered := by simp
  inside := by simp
  meet := by simp
  endpoint_inj := by simp

private theorem empty_faces : (trapezoidalMap emptyInput).val = {Rect[0, 4, 0, 4]} := by
  have hfree : emptyInput.freeRegion = Rect[0, 4, 0, 4] := by
    ext p
    simp [TrapezoidalMapInput.mem_freeRegion_iff, TrapezoidalMapInput.mem_endpoints_iff, emptyInput, mem_prod, mem_Ioo, mem_rect]
  have hconn : IsPreconnected Rect[0, 4, 0, 4] := isPreconnected_Ioo.prod isPreconnected_Ioo
  ext F
  rw [mem_trapezoidalMap_iff, hfree, mem_singleton_iff]
  have h₂ : (2, 2) ∈ Rect[0, 4, 0, 4] := by norm_num [mem_rect]
  exact ⟨fun ⟨p, hp, hF⟩ ↦ hF.symm.trans (hconn.connectedComponentIn hp), fun h ↦
    ⟨(2, 2), h₂, (hconn.connectedComponentIn h₂).trans h.symm⟩⟩

private def singleInput : TrapezoidalMapInput where
  segments := {((1, 2), (3, 2))}
  lo := (0, 0)
  hi := (4, 4)
  width := by norm_num
  height := by norm_num
  ordered := by simp
  inside := by
    intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    rw [horizontal_segment (by norm_num)]
    intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp
    change p.2 = 2 at h₃
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  meet := by simp
  endpoint_inj := by
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, InjOn, mem_insert_iff, mem_singleton_iff]
    rintro _ (rfl | rfl) _ (rfl | rfl) h <;> simp_all

private theorem single_free (p : Plane) : p ∈ singleInput.freeRegion ↔
    p ∈ Rect[0, 4, 0, 4] ∧ p.1 ≠ 1 ∧ p.1 ≠ 3 ∧ (p.1 ∈ Icc 1 3 → p.2 ≠ 2) := by
  rw [singleInput.mem_freeRegion_iff]
  simp only [TrapezoidalMapInput.mem_endpoints_iff, singleInput, Finset.mem_singleton,
    forall_eq, exists_eq_left, horizontal_segment (show (1 : ℝ) ≤ 3 by norm_num),
    mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨hR, hp, he⟩
    have no_endpoint (e : Plane) (he' : e = (1, 2) ∨ e = (3, 2)) (hx : p.1 = e.1) : False := by
      obtain ⟨y, hy, _, rfl⟩ := he e he' hx
      have hs : e.2 = 2 := by rcases he' with rfl | rfl <;> rfl
      rw [hs] at hy
      rcases le_total p.2 2 with h | h
      · rw [max_eq_right h] at hy
        exact (lt_irrefl _ hy.2)
      · rw [min_eq_right h] at hy
        exact (lt_irrefl _ hy.1)
    exact ⟨hR, no_endpoint _ (Or.inl rfl), no_endpoint _ (Or.inr rfl), fun hx hy ↦ hp ⟨hx, hy⟩⟩
  · rintro ⟨hR, h₁, h₃, hseg⟩
    refine ⟨hR, fun hp ↦ hseg hp.1 hp.2, ?_⟩
    rintro e (rfl | rfl) he
    · exact (h₁ he).elim
    · exact (h₃ he).elim

-- An open connected piece is a face if no free point of its closure lies outside it.
private theorem component_of_piece {U F : Set Plane} {p : Plane}
    (hopen : IsOpen F) (hconn : IsPreconnected F) (hp : p ∈ F)
    (hsub : F ⊆ U) (hcl : closure F ∩ U ⊆ F) : connectedComponentIn U p = F := by
  refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hp hsub)
  exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨p, mem_connectedComponentIn (hsub hp), hp⟩
    (fun _ h ↦ hcl ⟨h.1, connectedComponentIn_subset _ _ h.2⟩)

private theorem single_rectangle {a b c d : ℝ} {p : Plane} (hp : p ∈ Rect[a, b, c, d])
    (hsub : Rect[a, b, c, d] ⊆ singleInput.freeRegion)
    (hcl : ∀ q ∈ Icc a b ×ˢ Icc c d, q ∈ singleInput.freeRegion → q ∈ Rect[a, b, c, d]) :
    connectedComponentIn singleInput.freeRegion p = Rect[a, b, c, d] := by
  refine component_of_piece (isOpen_Ioo.prod isOpen_Ioo) (isPreconnected_Ioo.prod isPreconnected_Ioo)
    hp hsub fun q hq ↦ hcl q ?_ hq.2
  exact closure_minimal (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (isClosed_Icc.prod isClosed_Icc) hq.1

-- Compute the four components from the hand-calculated free region, not from the bound theorem.
private theorem single_faces : (trapezoidalMap singleInput).val =
    ({Rect[0, 1, 0, 4], Rect[1, 3, 0, 2], Rect[1, 3, 2, 4], Rect[3, 4, 0, 4]} : Set (Set Plane)) := by
  have left : ∀ p ∈ Rect[0, 1, 0, 4], connectedComponentIn singleInput.freeRegion p = Rect[0, 1, 0, 4] := by
    intro p hp
    refine single_rectangle hp (fun q hq ↦ (single_free q).2 ?_) (fun q hq hf ↦ ?_)
    · obtain ⟨⟨hx, hx'⟩, hy⟩ := hq
      exact ⟨⟨⟨hx, by linarith⟩, hy⟩, by linarith, by linarith, fun h ↦ (hx'.not_ge h.1).elim⟩
    · obtain ⟨hR, h₁, _, _⟩ := (single_free q).1 hf
      exact ⟨⟨hR.1.1, hq.1.2.lt_of_ne h₁⟩, hR.2⟩
  have right : ∀ p ∈ Rect[3, 4, 0, 4], connectedComponentIn singleInput.freeRegion p = Rect[3, 4, 0, 4] := by
    intro p hp
    refine single_rectangle hp (fun q hq ↦ (single_free q).2 ?_) (fun q hq hf ↦ ?_)
    · obtain ⟨⟨hx, hx'⟩, hy⟩ := hq
      exact ⟨⟨⟨by linarith, hx'⟩, hy⟩, by linarith, hx.ne', fun h ↦ (hx.not_ge h.2).elim⟩
    · obtain ⟨hR, _, h₃, _⟩ := (single_free q).1 hf
      exact ⟨⟨hq.1.1.lt_of_ne h₃.symm, hR.1.2⟩, hR.2⟩
  have below : ∀ p ∈ Rect[1, 3, 0, 2], connectedComponentIn singleInput.freeRegion p = Rect[1, 3, 0, 2] := by
    intro p hp
    refine single_rectangle hp (fun q hq ↦ (single_free q).2 ?_) (fun q hq hf ↦ ?_)
    · obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hq
      exact ⟨⟨⟨by linarith, by linarith⟩, hy, by linarith⟩, hx.ne', hx'.ne, fun _ ↦ hy'.ne⟩
    · obtain ⟨hR, h₁, h₃, hseg⟩ := (single_free q).1 hf
      exact ⟨⟨hq.1.1.lt_of_ne h₁.symm, hq.1.2.lt_of_ne h₃⟩, hR.2.1, hq.2.2.lt_of_ne (hseg hq.1)⟩
  have above : ∀ p ∈ Rect[1, 3, 2, 4], connectedComponentIn singleInput.freeRegion p = Rect[1, 3, 2, 4] := by
    intro p hp
    refine single_rectangle hp (fun q hq ↦ (single_free q).2 ?_) (fun q hq hf ↦ ?_)
    · obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hq
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, hy'⟩, hx.ne', hx'.ne, fun _ ↦ hy.ne'⟩
    · obtain ⟨hR, h₁, h₃, hseg⟩ := (single_free q).1 hf
      exact ⟨⟨hq.1.1.lt_of_ne h₁.symm, hq.1.2.lt_of_ne h₃⟩, hq.2.1.lt_of_ne (hseg hq.1).symm, hR.2.2⟩
  ext F
  rw [mem_trapezoidalMap_iff]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hR, h₁, h₃, hseg⟩ := (single_free p).1 hp
    by_cases hl : p.1 < 1
    · exact Or.inl (left p ⟨⟨hR.1.1, hl⟩, hR.2⟩)
    by_cases hr : 3 < p.1
    · exact Or.inr (Or.inr (Or.inr (right p ⟨⟨hr, hR.1.2⟩, hR.2⟩)))
    have hmid : p.1 ∈ Ioo (1 : ℝ) 3 := ⟨(le_of_not_gt hl).lt_of_ne h₁.symm, (le_of_not_gt hr).lt_of_ne h₃⟩
    rcases lt_or_gt_of_ne (hseg (Ioo_subset_Icc_self hmid)) with hy | hy
    · exact Or.inr (Or.inl (below p ⟨hmid, hR.2.1, hy⟩))
    · exact Or.inr (Or.inr (Or.inl (above p ⟨hmid, hy, hR.2.2⟩)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(1 / 2, 1), (single_free _).2 (by norm_num [mem_rect, mem_Icc]),
        left _ (by norm_num [mem_rect])⟩
    · exact ⟨(2, 1), (single_free _).2 (by norm_num [mem_rect, mem_Icc]),
        below _ (by norm_num [mem_rect])⟩
    · exact ⟨(2, 3), (single_free _).2 (by norm_num [mem_rect, mem_Icc]),
        above _ (by norm_num [mem_rect])⟩
    · exact ⟨(7 / 2, 1), (single_free _).2 (by norm_num [mem_rect, mem_Icc]),
        right _ (by norm_num [mem_rect])⟩

private noncomputable def wedgeInput : TrapezoidalMapInput := by
  classical
  refine {
    segments := {((1, 1), (3, 1)), ((1, 1), (4, 4))}
    lo := (0, 0)
    hi := (5, 5)
    width := by norm_num
    height := by norm_num
    ordered := ?_
    inside := ?_
    meet := ?_
    endpoint_inj := ?_ }
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num
  · intro s hs p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [horizontal_segment (by norm_num)] at hp
      obtain ⟨⟨h₁, h₂⟩, hy⟩ := hp
      change p.2 = 1 at hy
      exact ⟨⟨by linarith, by linarith⟩, by rw [hy]; norm_num⟩
    · obtain ⟨⟨h₁, h₂⟩, hy⟩ := (diagonal_segment (by norm_num)).1 hp
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have common (p : Plane) (h : p ∈ segment ℝ (1, 1) (3, 1))
        (d : p ∈ segment ℝ (1, 1) (4, 4)) : p = (1, 1) := by
      rw [horizontal_segment (by norm_num)] at h
      have hy : p.2 = 1 := h.2
      exact Prod.ext (((diagonal_segment (by norm_num)).1 d).2.symm.trans hy) hy
    intro s hs t ht hne p hp
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hne rfl).elim
    · rw [common p hp.1 hp.2]; simp
    · rw [common p hp.2 hp.1]; simp
    · exact (hne rfl).elim
  · simp only [InjOn, mem_iUnion, Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
      mem_singleton_iff]
    rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ h
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | rfl | norm_num at h

private theorem wedge_endpoints (p : Plane) : p ∈ wedgeInput.endpoints ↔
    p = (1, 1) ∨ p = (3, 1) ∨ p = (4, 4) := by
  classical
  simp only [TrapezoidalMapInput.mem_endpoints_iff, wedgeInput, Finset.mem_insert, Finset.mem_singleton,
    or_and_right, exists_or, exists_eq_left]
  tauto

-- The first hit (3,3) is included; the wall cannot continue to (3,4).
example : (3, 3) ∈ wedgeInput.walls ∧ (3, 4) ∉ wedgeInput.walls := by
  classical
  rw [wedgeInput.mem_walls_iff, wedgeInput.mem_walls_iff]
  constructor
  · refine ⟨by norm_num [wedgeInput], (3, 1), (wedge_endpoints _).2 (Or.inr (Or.inl rfl)), rfl, ?_⟩
    rintro ⟨s, hs, y, hy, hsy⟩
    simp only [wedgeInput, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [horizontal_segment (by norm_num)] at hsy
      have he : y = 1 := hsy.2
      norm_num [he] at hy
    · have he : y = 3 := ((diagonal_segment (by norm_num)).1 hsy).2
      norm_num [he] at hy
  · rintro ⟨_, e, he, hxe, hnone⟩
    rcases (wedge_endpoints e).1 he with rfl | rfl | rfl
    · norm_num at hxe
    · exact hnone ⟨((1, 1), (4, 4)), by simp [wedgeInput], 3, by norm_num,
        (diagonal_segment (by norm_num)).2 ⟨by norm_num, rfl⟩⟩
    · norm_num at hxe

-- The joining segment at y = 4 crosses x = 3 above the wall's first hit (3, 3).
example : ∃ F ∈ (trapezoidalMap wedgeInput).val, (5 / 2, 4) ∈ F ∧ (7 / 2, 4) ∈ F := by
  classical
  let joining : Set Plane := Icc (5 / 2) (7 / 2) ×ˢ {4}
  have hfree : joining ⊆ wedgeInput.freeRegion := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy' : y = 4 := hy
    subst y
    refine wedgeInput.mem_freeRegion_iff.2 ⟨?_, ?_, ?_⟩
    · change (x, (4 : ℝ)) ∈ Rect[0, 5, 0, 5]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num⟩
    · intro s hs hp
      simp only [wedgeInput, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [horizontal_segment (by norm_num)] at hp
        have h : (4 : ℝ) = 1 := hp.2
        norm_num at h
      · have h : (4 : ℝ) = x := ((diagonal_segment (by norm_num)).1 hp).2
        linarith [hx.2]
    · intro e he hxe
      rcases (wedge_endpoints e).1 he with rfl | rfl | rfl
      · change x = 1 at hxe
        linarith [hx.1]
      · change x = 3 at hxe
        subst x
        exact ⟨((1, 1), (4, 4)), by simp [wedgeInput], 3, by norm_num,
          (diagonal_segment (by norm_num)).2 ⟨by norm_num, rfl⟩⟩
      · change x = 4 at hxe
        linarith [hx.2]
  have hp : (5 / 2, 4) ∈ joining := by norm_num [joining, mem_prod, mem_Icc]
  have hq : (7 / 2, 4) ∈ joining := by norm_num [joining, mem_prod, mem_Icc]
  have hconn : IsPreconnected joining := isPreconnected_Icc.prod isPreconnected_singleton
  refine ⟨connectedComponentIn wedgeInput.freeRegion (5 / 2, 4),
    mem_trapezoidalMap_iff.2 ⟨(5 / 2, 4), hfree hp, rfl⟩, mem_connectedComponentIn (hfree hp), ?_⟩
  exact hconn.subset_connectedComponentIn hp hfree hq

-- With no lower hit the wall includes the box edge, even at a shared launch point.
example : (1, 0) ∈ wedgeInput.walls ∧ (1, 1) ∈ wedgeInput.walls := by
  classical
  have onWall (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : (1, y) ∈ wedgeInput.walls := by
    apply wedgeInput.mem_walls_iff.2
    refine ⟨?_, (1, 1), (wedge_endpoints _).2 (Or.inl rfl), rfl, ?_⟩
    · change (1, y) ∈ Icc (0 : ℝ) 5 ×ˢ Icc (0 : ℝ) 5
      exact ⟨by norm_num, hy.1, hy.2.trans (by norm_num)⟩
    · rintro ⟨s, hs, z, hz, hsz⟩
      have hlt : z < 1 := by
        have hz' : z < max y 1 := hz.2
        rwa [max_eq_right hy.2] at hz'
      simp only [wedgeInput, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [horizontal_segment (by norm_num)] at hsz
        exact hlt.ne hsz.2
      · exact hlt.ne ((diagonal_segment (by norm_num)).1 hsz).2
  exact ⟨onWall 0 (by norm_num), onWall 1 (by norm_num)⟩

private def triangle : Set Plane := {p | p.1 ∈ Ioo 1 3 ∧ 1 < p.2 ∧ p.2 < p.1}

private theorem triangle_free : triangle ⊆ wedgeInput.freeRegion := by
  classical
  intro p hp
  obtain ⟨⟨hx, hx'⟩, hy, hxy⟩ := hp
  refine (wedgeInput.mem_freeRegion_iff).2 ⟨?_, ?_, ?_⟩
  · change p ∈ Rect[0, 5, 0, 5]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro s hs hps
    simp only [wedgeInput, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [horizontal_segment (by norm_num)] at hps
      exact hy.ne' hps.2
    · exact hxy.ne ((diagonal_segment (by norm_num)).1 hps).2
  · intro e he heq
    rcases (wedge_endpoints e).1 he with rfl | rfl | rfl
    · exact (hx.ne' heq).elim
    · exact (hx'.ne heq).elim
    · exact ((hx'.trans (by norm_num : (3 : ℝ) < 4)).ne heq).elim

private theorem triangle_component : connectedComponentIn wedgeInput.freeRegion (2, 3 / 2) = triangle := by
  classical
  have hOpen : IsOpen triangle := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst))
  have hConv : Convex ℝ triangle := by
    intro p hp q hq a b ha hb hab
    obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄⟩ := hp
    obtain ⟨⟨hq₁, hq₂⟩, hq₃, hq₄⟩ := hq
    change a * p.1 + b * q.1 ∈ Ioo 1 3 ∧ 1 < a * p.2 + b * q.2 ∧
      a * p.2 + b * q.2 < a * p.1 + b * q.1
    rcases ha.eq_or_lt with rfl | ha'
    · simp_all
    rcases hb.eq_or_lt with rfl | hb'
    · simp_all
    exact ⟨⟨by nlinarith [mul_pos ha' (sub_pos.mpr hp₁), mul_pos hb' (sub_pos.mpr hq₁)],
      by nlinarith [mul_pos ha' (sub_pos.mpr hp₂), mul_pos hb' (sub_pos.mpr hq₂)]⟩,
      by nlinarith [mul_pos ha' (sub_pos.mpr hp₃), mul_pos hb' (sub_pos.mpr hq₃)],
      by nlinarith [mul_pos ha' (sub_pos.mpr hp₄), mul_pos hb' (sub_pos.mpr hq₄)]⟩
  refine component_of_piece hOpen hConv.isPreconnected (by norm_num [triangle]) triangle_free ?_
  rintro p ⟨hp, hf⟩
  let T : Set Plane := {p | p.1 ∈ Icc 1 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1}
  have hT : IsClosed T := (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_fst))
  have hsub : triangle ⊆ T := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.le⟩
  obtain ⟨⟨hx, hx'⟩, hy, hxy⟩ := closure_minimal hsub hT hp
  obtain ⟨_, hseg, hwall⟩ := (wedgeInput.mem_freeRegion_iff).1 hf
  have hy' : 1 < p.2 := hy.lt_of_ne fun h ↦ hseg ((1, 1), (3, 1)) (by simp [wedgeInput]) (by
    rw [horizontal_segment (by norm_num)]; exact ⟨⟨hx, hx'⟩, h.symm⟩)
  have hxy' : p.2 < p.1 := hxy.lt_of_ne fun h ↦ hseg ((1, 1), (4, 4)) (by simp [wedgeInput])
    ((diagonal_segment (by norm_num)).2 ⟨⟨hx, by linarith⟩, h⟩)
  refine ⟨⟨hy'.trans hxy', hx'.lt_of_ne ?_⟩, hy', hxy'⟩
  intro he
  obtain ⟨s, hs, y, hyint, hsy⟩ := hwall (3, 1) ((wedge_endpoints _).2 (Or.inr (Or.inl rfl))) he
  simp only [wedgeInput, Finset.mem_insert, Finset.mem_singleton] at hs
  have hMin : 1 < y := by simpa [min_eq_right hy] using hyint.1
  have hMax : y < p.2 := by simpa [max_eq_left hy] using hyint.2
  rcases hs with rfl | rfl
  · rw [horizontal_segment (by norm_num)] at hsy
    exact hMin.ne' hsy.2
  · have hey : y = p.1 := ((diagonal_segment (by norm_num)).1 hsy).2
    exact (hMax.trans hxy').ne hey

-- A client can identify a particular triangular face through its free-point component.
example : triangle ∈ (trapezoidalMap wedgeInput).val :=
  mem_trapezoidalMap_iff.2 ⟨(2, 3 / 2), triangle_free (by norm_num [triangle]), triangle_component⟩

-- Describe the four bounds without reading the certificate returned by the map. The lower
-- support is y = 1 and the upper support is y = x; the side endpoints are (1,1) and (3,1).
example : wedgeInput.HasTrapezoidalBounds triangle := by
  classical
  let b : Plane × Plane := ((1, 1), (3, 1))
  let t : Plane × Plane := ((1, 1), (4, 4))
  have hb (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 3) : lineY b.1 b.2 x = 1 := by
    have hseg : (x, (1 : ℝ)) ∈ segment ℝ b.1 b.2 := by
      dsimp [b]
      rw [horizontal_segment (by norm_num)]
      exact ⟨hx, rfl⟩
    exact ((mem_segment_iff_lineY (show b.1.1 < b.2.1 by norm_num [b])).1 hseg).2.2.symm
  have ht (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 3) : lineY t.1 t.2 x = x := by
    have hseg : (x, x) ∈ segment ℝ t.1 t.2 :=
      (diagonal_segment (by norm_num)).2 ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, rfl⟩
    exact ((mem_segment_iff_lineY (show t.1.1 < t.2.1 by norm_num [t])).1 hseg).2.2.symm
  have h1 : (1 : ℝ) ∈ Icc 1 3 := by norm_num
  have h3 : (3 : ℝ) ∈ Icc 1 3 := by norm_num
  refine wedgeInput.hasTrapezoidalBounds_of_input_supports (b := b) (t := t) (l := 1) (r := 3)
    (by simp [wedgeInput, b]) (by simp [wedgeInput, t]) (by norm_num) subset_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact Icc_subset_Icc le_rfl (by norm_num [t])
  · intro x hx
    rw [hb x hx, ht x hx]
    exact hx.1
  · refine Or.inr ⟨(1, 1), (wedge_endpoints _).2 (Or.inl rfl), rfl, ?_⟩
    rw [hb 1 h1, ht 1 h1]
    exact ⟨le_rfl, le_rfl⟩
  · refine Or.inr ⟨(3, 1), (wedge_endpoints _).2 (Or.inr (Or.inl rfl)), rfl, ?_⟩
    rw [hb 3 h3, ht 3 h3]
    norm_num
  · exact Or.inr (by rw [hb 3 h3, ht 3 h3]; norm_num)
  · ext p
    constructor
    · rintro ⟨hx, hl, hu⟩
      exact ⟨hx, (hb p.1 (Ioo_subset_Icc_self hx)).symm ▸ hl,
        (ht p.1 (Ioo_subset_Icc_self hx)).symm ▸ hu⟩
    · rintro ⟨hx, hl, hu⟩
      exact ⟨hx, (hb p.1 (Ioo_subset_Icc_self hx)) ▸ hl,
        (ht p.1 (Ioo_subset_Icc_self hx)) ▸ hu⟩

-- Clipping the same triangle at x = 2 leaves its supports intact but creates a right side
-- that is neither the box side nor the abscissa of any endpoint.
example : ¬ wedgeInput.HasTrapezoidalBounds {p : Plane | p.1 ∈ Ioo 1 2 ∧ 1 < p.2 ∧ p.2 < p.1} := by
  let F : Set Plane := {p : Plane | p.1 ∈ Ioo 1 2 ∧ 1 < p.2 ∧ p.2 < p.1}
  change ¬ wedgeInput.HasTrapezoidalBounds F
  have hproj : Prod.fst '' F = Ioo (1 : ℝ) 2 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.1
    · intro hx
      exact ⟨(x, (1 + x) / 2), ⟨hx, by linarith [hx.1], by linarith [hx.1]⟩, rfl⟩
  intro h
  obtain ⟨l, r, hlr, _, hr, habscissas⟩ := h.exists_abscissaInterval
  have hi : Ioo l r = Ioo (1 : ℝ) 2 := habscissas.symm.trans hproj
  have hc := congrArg closure hi
  rw [closure_Ioo hlr.ne, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)] at hc
  have hr2 := ((Icc_eq_Icc_iff hlr.le).1 hc).2
  rcases hr with hr | ⟨e, he, hxe⟩
  · have h5 : r = 5 := hr
    linarith
  · rcases (wedge_endpoints e).1 he with rfl | rfl | rfl <;> norm_num at hxe <;> linarith

/-! ## Size bounds and first-hit accounting -/

example : ((trapezoidalMap emptyInput).val).ncard = 1 := by
  rw [empty_faces, Set.ncard_singleton]

example : emptyInput.mapVertices.card = 4 := by
  classical
  norm_num [TrapezoidalMapInput.mapVertices, TrapezoidalMapInput.rectangleCorners,
    TrapezoidalMapInput.endpointFinset, emptyInput, Finset.card_insert_of_notMem]

-- The existing exact face description gives a sharp positive control for the face bound.
example : ((trapezoidalMap singleInput).val).ncard = 4 := by
  let A := Rect[0, 1, 0, 4]
  let B := Rect[1, 3, 0, 2]
  let C := Rect[1, 3, 2, 4]
  let E := Rect[3, 4, 0, 4]
  have distinct (s t : Set Plane) (p : Plane) (hs : p ∈ s) (ht : p ∉ t) : s ≠ t :=
    fun h => ht (h ▸ hs)
  have hAB : A ≠ B := distinct A B (1 / 2, 1) (by norm_num [A, mem_rect])
    (by norm_num [B, mem_rect])
  have hAC : A ≠ C := distinct A C (1 / 2, 1) (by norm_num [A, mem_rect])
    (by norm_num [C, mem_rect])
  have hAE : A ≠ E := distinct A E (1 / 2, 1) (by norm_num [A, mem_rect])
    (by norm_num [E, mem_rect])
  have hBC : B ≠ C := distinct B C (2, 1) (by norm_num [B, mem_rect]) (by norm_num [C, mem_rect])
  have hBE : B ≠ E := distinct B E (2, 1) (by norm_num [B, mem_rect]) (by norm_num [E, mem_rect])
  have hCE : C ≠ E := distinct C E (2, 3) (by norm_num [C, mem_rect]) (by norm_num [E, mem_rect])
  rw [single_faces]
  change ({A, B, C, E} : Set (Set Plane)).ncard = 4
  rw [Set.ncard_insert_of_notMem (by simp [hAB, hAC, hAE]),
    Set.ncard_insert_of_notMem (by simp [hBC, hBE]),
    Set.ncard_insert_of_notMem (by simp [hCE]), Set.ncard_singleton]

private theorem wedge_slice_three : wedgeInput.supportHeights 3 = ({0, 1, 3, 5} : Finset ℝ) := by
  classical
  norm_num [TrapezoidalMapInput.supportHeights, TrapezoidalMapInput.supports, wedgeInput,
    Finset.filter_insert, Finset.filter_singleton, mem_Icc, lineY]
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem wedge_hit_three : wedgeInput.hitAbove (3, 1) = ((3, 3) : Plane) := by
  classical
  have e : ((3, 1) : Plane) ∈ wedgeInput.endpoints := (wedge_endpoints _).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hx, hm, hgt, hleast⟩ := wedgeInput.hitAbove_spec e
  change (wedgeInput.hitAbove (3, 1)).2 ∈ wedgeInput.supportHeights 3 at hm
  change ∀ y ∈ wedgeInput.supportHeights 3, 1 < y → (wedgeInput.hitAbove (3, 1)).2 ≤ y at hleast
  rw [wedge_slice_three] at hm hleast
  have hu : (wedgeInput.hitAbove (3, 1)).2 ≤ 3 := hleast 3 (by simp) (by norm_num)
  have hl : 3 ≤ (wedgeInput.hitAbove (3, 1)).2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · norm_num [h] at hgt
    · norm_num [h] at hgt
    · exact h.ge
    · rw [h]; norm_num
  exact Prod.ext hx (le_antisymm hu hl)

-- The distinct shared launch occurs once. At x = 3 the internal hit, not the box lid, is used.
example : wedgeInput.endpointFinset = ({(1, 1), (3, 1), (4, 4)} : Finset Plane) := by
  classical
  ext e
  rw [wedgeInput.mem_endpointFinset, wedge_endpoints]
  simp

example : ((3, 3) : Plane) ∈ wedgeInput.mapVertices := by
  rw [wedgeInput.mem_mapVertices]
  exact Or.inr (Or.inr ⟨(3, 1), (wedge_endpoints _).mpr (Or.inr (Or.inl rfl)),
    Or.inl wedge_hit_three.symm⟩)

example : ((3, 3) : Plane) ∈ wedgeInput.walls ∧ ((3, 4) : Plane) ∉ wedgeInput.walls := by
  have he : ((3, 1) : Plane) ∈ wedgeInput.endpoints := (wedge_endpoints _).mpr (Or.inr (Or.inl rfl))
  have hl : (wedgeInput.hitBelow (3, 1)).2 < 1 := (wedgeInput.hitBelow_spec he).2.2.1
  change (((3, 1) : Plane).1, (3 : ℝ)) ∈ wedgeInput.walls ∧
    (((3, 1) : Plane).1, (4 : ℝ)) ∉ wedgeInput.walls
  rw [wedgeInput.mem_walls_at_endpoint_iff he, wedgeInput.mem_walls_at_endpoint_iff he,
    wedge_hit_three]
  exact ⟨⟨hl.le.trans (by norm_num), le_rfl⟩, fun h => (by norm_num : ¬ (4 : ℝ) ≤ 3) h.2⟩

example (D : TrapezoidalMapInput) (h : D.segments.card = 2) :
    D.mapVertices.card ≤ 16 ∧ (trapezoidalMap D).val.Finite ∧ (trapezoidalMap D).val.ncard ≤ 7 := by
  simpa [h] using D.trapezoidalMap_size

end Cslib.Algorithms.Lean.Geometry
