/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Geometry.LatticePointAsymptotics

-- For these radii, every valid integer coordinate is between -2 and 2.
private lemma card_small_disc (n : ℕ) (hn : n ≤ 5) :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ n} =
      (((Finset.Icc (-2 : ℤ) 2) ×ˢ Finset.Icc (-2 : ℤ) 2).filter
        (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ))).card := by
  let s := ((Finset.Icc (-2 : ℤ) 2) ×ˢ Finset.Icc (-2 : ℤ) 2).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (n : ℤ))
  change _ = s.card
  rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  have hcoord (a : ℤ) (hs : (a : ℝ) ^ 2 ≤ n) : a ∈ Finset.Icc (-2 : ℤ) 2 := by
    have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast hn
    have habs : |(a : ℝ)| < 3 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), sq_abs]
      linarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    have hlo' : (-3 : ℤ) < a := by exact_mod_cast hlo
    have hhi' : a < (3 : ℤ) := by exact_mod_cast hhi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [s, Finset.mem_filter, Finset.mem_product]
  constructor
  · intro hp
    exact ⟨⟨hcoord _ (by linarith [sq_nonneg (p.2 : ℝ)]),
      hcoord _ (by linarith [sq_nonneg (p.1 : ℝ)])⟩, by exact_mod_cast hp⟩
  · intro hp
    exact_mod_cast hp.2

-- The origin and the four unit axes are the entire closed disc at squared radius 1.
private lemma card_one :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 1} = 5 := by
  simpa using (card_small_disc 1 (by decide)).trans (by decide +kernel)

-- At squared radius 5 there are 3 + 5 + 5 + 5 + 3 points by first coordinate.
private lemma card_five :
    Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 5} = 21 := by
  simpa using (card_small_disc 5 (by decide)).trans (by decide +kernel)

example (x : ℝ) (hx : x = 1 ∨ x = 5) :
    |(Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ x} : ℝ) - Real.pi * x| ≤
      8 * Real.pi * Real.sqrt x := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by rcases hx with rfl | rfl <;> norm_num)
  have hmul : 8 * Real.pi ≤ 8 * Real.pi * Real.sqrt x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * Real.pi by positivity)
  refine le_trans ?_ hmul
  rcases hx with rfl | rfl
  · rw [card_one, abs_le]
    norm_num
    constructor <;> linarith [Real.pi_gt_three]
  · rw [card_five, abs_le]
    norm_num
    constructor <;> linarith [Real.pi_gt_three]

example : ∃ C : ℝ,
    |(Nat.card {p : ℤ × ℤ // (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 5} : ℝ) - Real.pi * 5| ≤
      C * Real.sqrt 5 := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.gauss_circle_asymptotic
  exact ⟨C, hC 5 (by norm_num)⟩
