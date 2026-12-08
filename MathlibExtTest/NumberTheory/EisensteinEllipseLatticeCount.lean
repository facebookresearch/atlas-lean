/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EisensteinEllipseLatticeCount
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset MetaMathlibExt

private theorem unit_ellipse_coord (x y : ℤ) (h : x ^ 2 + x * y + y ^ 2 ≤ 1) :
    -1 ≤ x ∧ x ≤ 1 := by
  have hs : x ^ 2 ≤ 2 := by nlinarith only [h, sq_nonneg (x + y), sq_nonneg y]
  constructor
  · by_contra! hx
    have h' := (sq_le_sq₀ (by decide : (0 : ℤ) ≤ 2) (by omega : 0 ≤ -x)).mpr
      (by omega : 2 ≤ -x)
    rw [neg_sq] at h'
    norm_num at h'
    omega
  · by_contra! hx
    have h' := (sq_le_sq₀ (by decide : (0 : ℤ) ≤ 2) (by omega : 0 ≤ x)).mpr
      (by omega : 2 ≤ x)
    norm_num at h'
    omega

-- At level one the origin and the six points on the boundary all contribute.
private theorem unit_ellipse_card :
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (1 : ℤ)} = 7 := by
  let S : Set (ℤ × ℤ) := {p | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (1 : ℤ)}
  let box := (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter
    fun p => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (1 : ℤ)
  have hS : S = (box : Set (ℤ × ℤ)) := by
    ext p
    change p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (1 : ℤ) ↔ p ∈ box
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun hp => ⟨⟨unit_ellipse_coord p.1 p.2 hp, unit_ellipse_coord p.2 p.1 ?_⟩, hp⟩,
      And.right⟩
    rw [show p.2 ^ 2 + p.2 * p.1 + p.1 ^ 2 = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 by ring]
    exact hp
  change Nat.card S = 7
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

example : ∃ C : ℝ, |7 - 2 / 3 * Real.sqrt 3 * Real.pi| ≤ C := by
  obtain ⟨C, hC⟩ := card_eisenstein_ellipse_asymptotic
  refine ⟨C, ?_⟩
  simpa only [Nat.cast_one, unit_ellipse_card, Nat.cast_ofNat, Real.sqrt_one, mul_one] using
    hC 1 le_rfl
