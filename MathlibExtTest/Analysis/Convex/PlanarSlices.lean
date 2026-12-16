/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.PlanarSlices

open ConvexPlanarSlices Set Metric Bornology

-- The selected point may have the same x-coordinate as the left endpoint but a different height.
example : ∃ s : ℝ → ℝ, Continuous s ∧ s 0 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Icc 0 1 := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨s, hs, h0, hsec⟩ := exists_continuous_section hK (a := 0) (b := 1) (x := 0)
    (u := 0) (v := 0) (y := 1) (by norm_num [K]) (by norm_num [K]) (by norm_num [K]) (by norm_num)
  exact ⟨s, hs, h0, fun t ht => (hsec t ht).2⟩

-- A vertical segment has singleton projection but two distinct extremal values.
example : ∃ (a b : ℝ) (l u : ℝ → ℝ), a = 2 ∧ b = 2 ∧ ContinuousOn l (Icc a b) ∧
    ContinuousOn u (Icc a b) ∧ l 2 = -1 ∧ u 2 = 3 := by
  let K := Icc (2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 3
  have h₁ : ((2, -1) : ℝ × ℝ) ∈ K := by norm_num [K]
  have h₂ : ((2, 3) : ℝ × ℝ) ∈ K := by norm_num [K]
  obtain ⟨a, b, l, u, hab, hl, hu, hle, h⟩ := exists_closed_vertical_strip (K := K)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) ⟨_, h₁⟩
  have hx (t) (ht : t ∈ Icc a b) : t = 2 := by
    have H := (h t (l t)).mpr ⟨ht, le_rfl, hle t ht⟩
    exact le_antisymm H.1.2 H.1.1
  have L := (h 2 (-1)).mp h₁
  have R := (h 2 3).mp h₂
  have hp := (h 2 (l 2)).mpr ⟨L.1, le_rfl, hle _ L.1⟩
  have hq := (h 2 (u 2)).mpr ⟨R.1, hle _ R.1, le_rfl⟩
  exact ⟨a, b, l, u, hx _ (left_mem_Icc.mpr hab), hx _ (right_mem_Icc.mpr hab), hl, hu,
    le_antisymm L.2.1 hp.2.1, le_antisymm hq.2.2 R.2.2⟩

private def triangle : Set (ℝ × ℝ) :=
  (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {p | p.2 - p.1 < 0}

-- Two different sections of an open triangle recover their strict endpoints, not closed ones.
example : ∃ (a b c d : ℝ) (l u h k : ℝ → ℝ),
    ContinuousOn l (Icc a b) ∧ ContinuousOn u (Icc a b) ∧
    ContinuousOn h (Icc c d) ∧ ContinuousOn k (Icc c d) ∧
    (∀ y, y ∈ Ioo (0 : ℝ) (1/2) ↔ y ∈ Ioo (l (1/2)) (u (1/2))) ∧
    (∀ x, x ∈ Ioo (1/4 : ℝ) 1 ↔ x ∈ Ioo (h (1/4)) (k (1/4))) := by
  have ho : IsOpen triangle := (isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)
  have hb : IsBounded triangle := ((isBounded_Ioo (0 : ℝ) 1).prod (isBounded_Ioo 0 1)).subset
    inter_subset_left
  have hc : Convex ℝ triangle := ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter
    ((convex_Iio (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ))
  have hp : ((1/2, 1/4) : ℝ × ℝ) ∈ triangle := by norm_num [triangle]
  obtain ⟨⟨a, b, l, u, -, hl, hu, hv⟩, ⟨c, d, h, k, -, hh, hk, hz⟩⟩ :=
    exists_vertical_and_horizontal_strips ho hb hc ⟨_, hp⟩
  refine ⟨a, b, c, d, l, u, h, k, hl, hu, hh, hk, ?_, ?_⟩
  · intro y
    have H := hv (1/2) y
    rw [and_iff_right ((hv _ _).mp hp).1] at H
    rw [← H]; simp only [triangle, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq]
    constructor <;> intro hy <;> obtain ⟨_, _⟩ := hy <;> constructor <;> norm_num at * <;> grind
  · intro x
    have H := hz x (1/4)
    rw [and_iff_right ((hz _ _).mp hp).1] at H
    rw [← H]; simp only [triangle, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq]
    constructor <;> intro hx <;> obtain ⟨_, _⟩ := hx <;> constructor <;> norm_num at * <;> grind
