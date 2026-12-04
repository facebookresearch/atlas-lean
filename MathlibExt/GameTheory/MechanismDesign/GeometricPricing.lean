/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometric prices and Bernoulli probability estimates -/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The high value of bidder `i` in the two-point pricing example. -/
noncomputable def geometricHigh (i : ℕ) : ℝ := (2 : ℝ) ^ (i + 2)

/-- The probability of the high value; posting that value to this bidder alone earns one. -/
noncomputable def geometricMass (i : ℕ) : ℝ := (geometricHigh i)⁻¹

lemma geometricHigh_succ (i : ℕ) : geometricHigh (i + 1) = 2 * geometricHigh i := by
  simp only [geometricHigh, show i + 1 + 2 = (i + 2) + 1 by omega, pow_succ]
  ring

lemma one_lt_geometricHigh (i : ℕ) : 1 < geometricHigh i := by
  induction i with
  | zero => norm_num [geometricHigh]
  | succ i ih => rw [geometricHigh_succ]; linarith

lemma geometricMass_pos (i : ℕ) : 0 < geometricMass i :=
  inv_pos.mpr ((zero_lt_one : (0 : ℝ) < 1).trans (one_lt_geometricHigh i))

lemma geometricMass_lt_one (i : ℕ) : geometricMass i < 1 := by
  exact inv_lt_one_of_one_lt₀ (one_lt_geometricHigh i)

lemma geometricHigh_mul_geometricMass (i : ℕ) : geometricHigh i * geometricMass i = 1 := by
  rw [geometricMass, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans (one_lt_geometricHigh i)))]

lemma geometricMass_succ (i : ℕ) : geometricMass (i + 1) = geometricMass i / 2 := by
  simp [geometricMass, geometricHigh_succ, div_eq_mul_inv, mul_comm]

/-- The total probability of a high draw, summed over all `n` marginals, is at most one half. -/
lemma sum_geometricMass_le (n : ℕ) : ∑ i : Fin n, geometricMass i ≤ 1 / 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  suffices ∑ i ∈ range n, geometricMass i + 2 * geometricMass n = 1 / 2 by
    linarith [geometricMass_pos n]
  induction n with
  | zero => norm_num [geometricMass, geometricHigh]
  | succ n ih => rw [sum_range_succ, geometricMass_succ]; linarith

/-- Multiplying the geometric upper tail by its cutoff price costs at most two. -/
lemma mul_sum_geometricMass_ge (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p * (∑ i : Fin n, if p ≤ geometricHigh i then geometricMass i else 0) ≤ 2 := by
  let E (i : ℕ) := min 2 (2 * (p * geometricMass i))
  have En (i : ℕ) : 0 ≤ E i := le_min (by norm_num)
    (mul_nonneg (by norm_num) (mul_nonneg hp (geometricMass_pos i).le))
  have step (i : ℕ) :
      p * (if p ≤ geometricHigh i then geometricMass i else 0) ≤ E i - E (i + 1) := by
    have ha : 0 ≤ p * geometricMass i := mul_nonneg hp (geometricMass_pos i).le
    have hb : 2 * (p * geometricMass (i + 1)) = p * geometricMass i := by
      rw [geometricMass_succ]
      ring
    by_cases h : p ≤ geometricHigh i
    · have hc : p * geometricMass i ≤ 1 :=
        (mul_le_mul_of_nonneg_right h (geometricMass_pos i).le).trans_eq
          (geometricHigh_mul_geometricMass i)
      simp only [E, ite_eq_left h, hb,
        min_eq_right (show 2 * (p * geometricMass i) ≤ 2 by linarith),
        min_eq_right (show p * geometricMass i ≤ 2 by linarith)]
      linarith
    · rw [ite_eq_right h, mul_zero, sub_nonneg]
      dsimp only [E]
      rw [hb]
      exact min_le_min_left _ (by linarith)
  rw [Fin.sum_univ_eq_sum_range (fun i => if p ≤ geometricHigh i then geometricMass i else 0),
    mul_sum]
  calc
    ∑ i ∈ range n, p * (if p ≤ geometricHigh i then geometricMass i else 0) ≤
        ∑ i ∈ range n, (E i - E (i + 1)) := sum_le_sum fun i _ => step i
    _ = E 0 - E n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    _ ≤ 2 := (sub_le_self _ (En n)).trans (min_le_left _ _)

/-- A union bound in product form, valid including an empty finite index set. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ha := h i (mem_insert_self i s)
    have hs : ∀ j ∈ s, a j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => h j (mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj => (hs j hj).1
    rw [sum_insert hi, prod_insert hi]
    calc
      _ ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by nlinarith [mul_nonneg ha.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr ha.2)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
