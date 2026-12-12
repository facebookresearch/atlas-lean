/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Colimit.DegreeDenominators
import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory Limits IntegerDegreeTower AddSubgroup Finsupp

-- A signed integer is read at its own stage, not one stage later.
example : factorialIso.hom (colimit.ι (diagram (fun n => (n : ℤ) + 1)) 4 (-9 : ℤ)) = -3 / 8 := by
  exact (factorialIso_read 4 (-9)).trans (by norm_num [Nat.factorial])

example : ((powerIso 3).hom (colimit.ι (diagram (fun _ => (3 : ℤ))) 3 (-6 : ℤ)) : ℚ) = -2 / 9 := by
  exact (powerIso_read 3 3 (-6)).trans (by norm_num)

-- Cancellation matters: 6/18 is in the localization at 3, but 6/15 is not.
example : (6 / 18 : ℚ) ∈ away 3 ∧ (6 / 15 : ℚ) ∉ away 3 := by
  rw [prime_denominator 3 (by decide), prime_denominator 3 (by decide)]
  constructor
  · exact ⟨1, by decide +kernel⟩
  · rintro ⟨k, h⟩
    rw [show (6 / 15 : ℚ).den = 5 by decide +kernel] at h
    have hd : 5 ∣ 3 ^ k := h ▸ dvd_refl _
    exact (by decide : ¬5 ∣ 3) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) hd)

-- A composite degree generates more than pure powers of that degree as reduced denominators.
example : (1 / 4 : ℚ) ∈ away 6 := (mem_away_iff 6 _).mpr ⟨2, by decide +kernel⟩

-- The subgroup need not contain one. The chosen generator's denominator is first available
-- at stage two; the same rational cannot be reached from stage one.
private abbrev H := zmultiples (3 / 2 : ℚ)

example : let s := subgroupTower H
    (∃ z : ℤ, ((subgroupIso H).hom (colimit.ι (diagram s.degree) 2 z) : ℚ) = 3 / 2) ∧
      ¬ ∃ z : ℤ, ((subgroupIso H).hom (colimit.ι (diagram s.degree) 1 z) : ℚ) = 3 / 2 := by
  intro s
  exact ⟨(subgroup_stage_iff H 2 _).mpr ⟨mem_zmultiples _, by decide +kernel⟩,
    fun h => (by decide +kernel : ¬ (3 / 2 : ℚ).den ∣ Nat.factorial 1)
      ((subgroup_stage_iff H 1 _).mp h).2⟩

-- The zero subgroup uses zero maps, never an injective multiplication on the stage integers.
example (n : ℕ) : (diagram (subgroupTower ⊥).degree).map (homOfLE (Nat.le_succ n)) = 0 := by
  rw [successor]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (subgroupTower ⊥).degree n * (x : ℤ) = 0; rw [subgroupTower_bot, zero_mul]

-- The single vector with a negative degree records the sign in the relation explicitly.
example : let d : ℕ → ℤ := fun _ => -3
    difference d (single 2 (-2)) = single 2 (-2) - single 3 6 ∧
    stageClass d 2 (-2) = stageClass d 3 6 :=
  ⟨difference_single .., stageClass_next ..⟩

-- Equality of finite sums is governed by the relations of that same degree tower.
example : let c := powerTower 3
    let x : Free := single 0 2 - single 1 6 + (single 1 5 - single 2 15)
    ∃! y, difference c.degree y = x := by
  intro c x
  apply (c.weightedSum_eq_zero_iff x).mp
  dsimp only [x]; rw [map_add, map_sub, map_sub, c.weightedSum_single, c.weightedSum_single,
    c.weightedSum_single, c.weightedSum_single]
  apply Subtype.ext
  have h (n : ℕ) : (c.generator n : ℚ) = ((3 : ℚ) ^ n)⁻¹ := powerTower_gen 3 n
  change (2 : ℤ) • (c.generator 0 : ℚ) - (6 : ℤ) • (c.generator 1 : ℚ) +
    ((5 : ℤ) • (c.generator 1 : ℚ) - (15 : ℤ) • (c.generator 2 : ℚ)) = 0
  rw [h, h, h]; norm_num

-- Degree four and degree two give the same embedded subgroup, not only isomorphic groups.
example : fractions (fun _ => 4) = fractions (fun _ => 2) := by
  apply le_antisymm
  · apply (fractions_le_iff _ (fun _ => by decide) _ (fun _ => by decide)).mpr
    intro n; refine ⟨2 * n, ?_⟩
    rw [denominator_const, denominator_const, pow_mul]; exact dvd_refl _
  · apply (fractions_le_iff _ (fun _ => by decide) _ (fun _ => by decide)).mpr
    intro n; refine ⟨n, ?_⟩; rw [denominator_const, denominator_const]
    exact pow_dvd_pow_of_dvd (by decide : 2 ∣ 4) n

-- Inside the rationals, the two primary localizations are genuinely different.
example : (1 / 2 : ℚ) ∈ away 2 ∧ (1 / 2 : ℚ) ∉ away 3 := by
  constructor
  · exact (mem_away_iff 2 _).mpr ⟨1, by decide +kernel⟩
  · intro h; obtain ⟨n, hn⟩ := (mem_away_iff 3 _).mp h
    have he : 2 ∣ 3 ^ n := (show (1 / 2 : ℚ).den = 2 by decide +kernel) ▸ hn
    exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow he)
