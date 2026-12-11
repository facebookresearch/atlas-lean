/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BigBangAncestralReconstruction

open Phylogenetics.AncestralState Set

example : (∑ i : Fin 2, Real.cos (Real.pi * (fun _ : Fin 2 ↦ (0 : ℝ)) i) / (1 / 2)) /
    (2 : ℝ) ∉ Icc (-1 : ℝ) 1 := by
  have h := one_lt_boundedBrownian_correctedMean (k := 1) (fun _ ↦ 0)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  exact fun hm ↦ h.not_ge hm.2

-- Nonclosed transformed state range: no closest point in `(0, 1)` exists at zero.
example (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ → Ioo (0 : ℝ) 1, Measurable d ∧
      ∀ x (ρ : Ioo (0 : ℝ) 1), dist (d x : ℝ) ρ ≤ 2 * dist x ρ + 3 * δ := by
  let : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  exact exists_measurable_score_decoder Subtype.val hδ

-- The ordinary Brownian transition family satisfies the moment assumptions at all heights.
open MeasureTheory ProbabilityTheory in
private noncomputable def brownianTrait (H : ℝ) : AffineTrait ℝ H where
  K t := ⟨fun ρ ↦ gaussianReal ρ t.toNNReal,
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩
  markov _ := ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  φ := id
  embedding := .id
  u _ := 1
  v _ := 0
  C _ := 1
  C_nonneg _ := zero_le_one
  continuous_u := continuousOn_const
  continuous_v := continuousOn_const
  u_pos _ _ := zero_lt_one
  square_integrable t _ ρ := memLp_id_gaussianReal' 2 (by norm_num)
  mean t _ ρ := by simpa using (integral_id_gaussianReal (μ := ρ) (v := t.toNNReal))
  var_bound t ht ρ := by simpa [Real.coe_toNNReal _ ht.1] using
    (variance_id_gaussianReal (μ := ρ) (v := t.toNNReal)).le

-- Equal-length branches issuing either from the root or from a common positive stem.
private def stemStar (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) : LineageTree (ℝ × ℕ) where
  H := 1
  height _ := 1
  split i j := if i = j then 1 else b
  path i s := (min s 1, if min s 1 ≤ b then 0 else i + 1)
  depth := Prod.fst
  height_pos _ := zero_lt_one
  height_le _ := le_rfl
  split_nonneg _ _ := by split <;> first | exact hb | norm_num
  split_self _ := by simp
  split_comm i j := by simp [eq_comm]
  split_lt h := by simpa [h] using hb₁
  depth_path _ _ _ := rfl
  stopped _ _ h := by simp [min_eq_right h]
  same_path hij s _ := by
    by_cases hs : s ≤ b
    · simp [min_le_of_left_le hs, hs, hij]
    · have hmin : ¬min s 1 ≤ b := not_le.mpr (lt_min (lt_of_not_ge hs) hb₁)
      simp [hmin, hs, hij]

example : (stemStar 0 le_rfl zero_lt_one).BigBang := by
  classical
  intro s hs
  have hi : Function.Injective (fun i ↦ (stemStar 0 le_rfl zero_lt_one).path i s) := by
    intro i j h
    have hmin : ¬min s 1 ≤ 0 := not_le.mpr (lt_min hs zero_lt_one)
    simpa [stemStar, hmin] using congrArg Prod.snd h
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_range] using
    (Filter.tendsto_id : Filter.Tendsto (fun n : ℕ ↦ n) Filter.atTop Filter.atTop)

example : ¬(stemStar (1 / 2) (by norm_num) (by norm_num)).BigBang := by
  classical
  intro h
  obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp (h (1/2) (by norm_num))) 2).exists
  have hsub : ((Finset.range n).image (fun i ↦
      (stemStar (1/2) (by norm_num) (by norm_num)).path i (1/2))) ⊆ {(1/2, 0)} := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    norm_num [stemStar]
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega
