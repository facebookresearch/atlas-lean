/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetDerived

namespace MetaMathlibExt.isSelfSimilarCompactSet_derivedSet_enum

open Ordinal

private theorem omega_le_endpoint : ω ≤ (ω ^ ω : Ordinal.{0}) := by
  calc
    ω = ω ^ (1 : Ordinal) := (opow_one _).symm
    _ ≤ ω ^ ω := opow_le_opow_right omega0_pos one_lt_omega0.le

variable {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
  {f g : Ordinal.{0} → ℝ}
  (hf : StrictAntiOn f (Set.Iic (ω ^ ω))) (hfK : f '' Set.Iic (ω ^ ω) = K)
  (hg : StrictAntiOn g (Set.Iic (ω ^ ω)))

-- The first point of the second derived set occurs at index ω².
example (hgK : g '' Set.Iic (ω ^ ω) = derivedSet^[2] K) :
    g 0 = f (ω ^ (2 : Ordinal)) := by
  simpa using isSelfSimilarCompactSet_derivedSet_enum hK (n := 2) (by decide) hf hfK hg hgK
    (α := 0) zero_le

-- At the first infinite index, adding one on the left fixes ω.
example (hgK : g '' Set.Iic (ω ^ ω) = derivedSet K) :
    g ω = f (ω * ω) := by
  simpa only [Nat.cast_one, opow_one, one_add_omega0] using
    isSelfSimilarCompactSet_derivedSet_enum hK (n := 1) le_rfl hf hfK hg
      (by simpa only [Function.iterate_one] using hgK) omega_le_endpoint

-- Every positive finite iterate retains the last point.
example {n : ℕ} (hn : 1 ≤ n) (hgK : g '' Set.Iic (ω ^ ω) = derivedSet^[n] K) :
    g (ω ^ ω) = f (ω ^ ω) := by
  simpa only [one_add_of_omega0_le omega_le_endpoint, ← opow_add, natCast_add_omega0] using
    isSelfSimilarCompactSet_derivedSet_enum hK hn hf hfK hg hgK (α := ω ^ ω) le_rfl

end MetaMathlibExt.isSelfSimilarCompactSet_derivedSet_enum

namespace MetaMathlibExt

open Ordinal Order Set

-- Check membership in the real layer directly using the first two points of the derived set.
example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
    {f g : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    (hg : StrictAntiOn g (Iic (ω ^ ω))) (hgK : g '' Iic (ω ^ ω) = derivedSet K) :
    f 0 ∈ selfSimilarLayer K 0 ∧ f 1 ∈ selfSimilarLayer K 0 ∧
      f (ω + 1) ∈ selfSimilarLayer K 0 ∧ f ω ∉ selfSimilarLayer K 0 := by
  have hω : (ω : Ordinal.{0}) ≤ ω ^ ω :=
    isSelfSimilarCompactSet_derivedSet_enum.omega_le_endpoint
  have h₂ : (ω * 2 : Ordinal.{0}) ≤ ω ^ ω := by
    calc
      ω * 2 ≤ ω * ω := (isNormal_mul_right omega0_pos).monotone (natCast_lt_omega0 2).le
      _ = ω ^ (1 + 1 : Ordinal) := by rw [opow_add_one, opow_one]
      _ ≤ ω ^ ω := by
        rw [one_add_one_eq_two]
        exact opow_le_opow_right omega0_pos (natCast_lt_omega0 2).le
  have hnext : (ω + 1 : Ordinal.{0}) < ω * 2 := by
    have htwo : (2 : Ordinal.{0}) = succ 1 := by rw [succ_eq_add_one, one_add_one_eq_two]
    rw [htwo, Ordinal.mul_succ, mul_one]
    exact add_right_strictMono one_lt_omega0
  have h₀ : (0 : Ordinal.{0}) ≤ ω ^ ω := zero_le
  have hgval {β : Ordinal.{0}} (hβ : β ≤ ω ^ ω) : g β = f (ω * (1 + β)) := by
    simpa only [Nat.cast_one, opow_one] using
      isSelfSimilarCompactSet_derivedSet_enum hK (n := 1) le_rfl hf hfK hg
        (by simpa only [Function.iterate_one] using hgK) hβ
  have hg0 : g 0 = f ω := by simpa only [add_zero, mul_one] using hgval zero_le
  have h₁ : (1 : Ordinal.{0}) ≤ ω ^ ω := one_lt_omega0.le.trans hω
  have hg1 : g 1 = f (ω * 2) := by simpa only [one_add_one_eq_two] using hgval h₁
  have hmem {β : Ordinal.{0}} (hβ : β ≤ ω ^ ω) : f β ∈ K :=
    hfK ▸ mem_image_of_mem f hβ
  have hnot_before {β : Ordinal.{0}} (hβ : β < ω) : f β ∉ derivedSet K := by
    rw [← hgK]
    rintro ⟨γ, hγ, heq⟩
    have hle := hg.antitoneOn (mem_Iic.mpr h₀) hγ zero_le
    rw [heq, hg0] at hle
    exact (hf (hβ.le.trans hω) hω hβ).not_ge hle
  have hs : (ω + 1 : Ordinal.{0}) ≤ ω ^ ω := hnext.le.trans h₂
  have hnot_next : f (ω + 1) ∉ derivedSet K := by
    rw [← hgK]
    rintro ⟨γ, hγ, heq⟩
    by_cases hγ0 : γ = 0
    · rw [hγ0, hg0] at heq
      exact (hf hω hs (lt_add_one ω)).ne' heq
    · have hγ1 : (1 : Ordinal.{0}) ≤ γ := one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hγ0)
      have hle := hg.antitoneOn (show (1 : Ordinal.{0}) ∈ Iic (ω ^ ω) from h₁) hγ hγ1
      rw [heq, hg1] at hle
      exact (hf hs h₂ hnext).not_ge hle
  have hωmem : f ω ∈ derivedSet K := hgK ▸ ⟨0, mem_Iic.mpr h₀, hg0⟩
  simp only [selfSimilarLayer_zero, mem_sdiff]
  exact ⟨⟨hmem h₀, hnot_before omega0_pos⟩, ⟨hmem h₁, hnot_before one_lt_omega0⟩,
    ⟨hmem hs, hnot_next⟩, fun h => h.2 hωmem⟩

-- The first infinite index skips the limit point, unlike the first two finite indices.
example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
    {f t : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    (ht : StrictAntiOn t (Iio (ω ^ ω))) (htK : t '' Iio (ω ^ ω) = selfSimilarLayer K 0) :
    t 0 = f 0 ∧ t 1 = f 1 ∧ t ω = f (ω + 1) := by
  have hω : (ω : Ordinal.{0}) < ω ^ ω := by
    calc
      ω = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ < ω ^ ω := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  exact ⟨(isSelfSimilarCompactSet_layer_zero_enum hK hf hfK ht htK
      (omega0_pos.trans hω)).1 omega0_pos,
    (isSelfSimilarCompactSet_layer_zero_enum hK hf hfK ht htK
      (one_lt_omega0.trans hω)).1 one_lt_omega0,
    (isSelfSimilarCompactSet_layer_zero_enum hK hf hfK ht htK hω).2 le_rfl⟩

-- Check the first layer directly: its largest point is at ω, while ω² is removed.
example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
    {f g₁ g₂ : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    (hg₁ : StrictAntiOn g₁ (Iic (ω ^ ω))) (hg₁K : g₁ '' Iic (ω ^ ω) = derivedSet^[1] K)
    (hg₂ : StrictAntiOn g₂ (Iic (ω ^ ω))) (hg₂K : g₂ '' Iic (ω ^ ω) = derivedSet^[2] K) :
    IsGreatest (selfSimilarLayer K 1) (f ω) ∧
      f (ω ^ (2 : Ordinal)) ∉ selfSimilarLayer K 1 := by
  have hlt : (ω : Ordinal.{0}) < ω ^ (2 : Ordinal) := by
    calc
      ω = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ < ω ^ (2 : Ordinal) := (opow_lt_opow_iff_right one_lt_omega0).2 (by
        exact_mod_cast (show (1 : ℕ) < 2 by decide))
  have h₂ : (ω ^ (2 : Ordinal) : Ordinal.{0}) ≤ ω ^ ω :=
    opow_le_opow_right omega0_pos (natCast_lt_omega0 2).le
  have h₀ : (0 : Ordinal.{0}) ∈ Iic (ω ^ ω) := mem_Iic.mpr zero_le
  have h₁val : g₁ 0 = f ω := by
    simpa using isSelfSimilarCompactSet_derivedSet_enum hK (n := 1) le_rfl hf hfK hg₁ hg₁K
      (α := 0) zero_le
  have h₂val : g₂ 0 = f (ω ^ (2 : Ordinal)) := by
    simpa using isSelfSimilarCompactSet_derivedSet_enum hK (n := 2) (by decide) hf hfK hg₂ hg₂K
      (α := 0) zero_le
  have hLayer : selfSimilarLayer K 1 = derivedSet^[1] K \ derivedSet^[2] K := by
    rw [selfSimilarLayer_succ K 0, selfSimilarLayer_zero]
    rfl
  rw [hLayer, ← hg₁K, ← hg₂K]
  refine ⟨⟨⟨⟨0, h₀, h₁val⟩, ?_⟩, ?_⟩, fun h => h.2 ⟨0, h₀, h₂val⟩⟩
  · rintro ⟨β, hβ, hEq⟩
    have hb := hg₂.antitoneOn h₀ hβ zero_le
    rw [hEq, h₂val] at hb
    exact (hf (hlt.le.trans h₂) h₂ hlt).not_ge hb
  · rintro x ⟨⟨β, hβ, rfl⟩, _⟩
    rw [← h₁val]
    exact hg₁.antitoneOn h₀ hβ zero_le

-- Client checks on the higher-layer enumeration at 0 and at ω.
example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
    {f t : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    (ht : StrictAntiOn t (Iio (ω ^ ω))) (htK : t '' Iio (ω ^ ω) = selfSimilarLayer K 1) :
    t 0 = f ω ∧ t ω = f (ω * (ω + 1)) := by
  have hω : (ω : Ordinal.{0}) < ω ^ ω := by
    calc
      ω = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ < ω ^ ω := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  constructor
  · simpa using isSelfSimilarCompactSet_layer_enum hK le_rfl hf hfK ht htK
      (α := 0) (omega0_pos.trans hω)
  · simpa using isSelfSimilarCompactSet_layer_enum hK le_rfl hf hfK ht htK hω

end MetaMathlibExt
