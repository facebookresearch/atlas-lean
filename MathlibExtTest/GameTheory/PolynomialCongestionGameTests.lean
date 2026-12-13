/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PolynomialCongestionGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

noncomputable section

namespace MathlibExtTest.GameTheory.PolynomialCongestionGame

open MathlibExt.GameTheory.PolynomialCongestionGame
open MathlibExt.GameTheory.PotentialGame
open MathlibExt.GameTheory.NoRegretDynamics

private def golden : ℝ := (1 + Real.sqrt 5) / 2

private theorem one_lt_golden : 1 < golden := by
  have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 5 by norm_num)
  rw [Real.sqrt_one] at h
  unfold golden
  linarith

private theorem golden_root : golden ^ (1 + 1 : ℕ) = (1 + golden) ^ (1 : ℕ) := by
  unfold golden
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- The degree-one equation selects the golden ratio, not the affine integer-load constant. -/
example {t : ℝ} (ht : 1 < t) (he : t ^ (2 : ℕ) = 1 + t) : t = golden := by
  exact (existsUnique_polynomialRoot 1 (by decide)).unique
    ⟨ht, by simpa only [pow_one] using he⟩ ⟨one_lt_golden, golden_root⟩

/-- The degree-one inequality applies directly at the golden root. -/
example {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (1 : ℕ) - smoothMu 1 golden * x ^ (1 + 1 : ℕ) ≤ smoothLambda 1 golden :=
  pow_add_one_sub_le_smoothLambda (d := 1) one_lt_golden golden_root hx

/-- Compare two users against three incumbent users at a quadratic latency. -/
example {φ : ℝ} (hφ : 1 < φ) (he : φ ^ (2 + 1 : ℕ) = (1 + φ) ^ (2 : ℕ)) :
    (32 : ℝ) ≤ 8 * smoothLambda 2 φ + 27 * smoothMu 2 φ := by
  have h := nat_monomial_smoothness (d := 2) (j := 2) le_rfl hφ he 2 3
  norm_num at h
  linarith only [h]

/-- The constant term also uses the degree-two parameters, even with zero incumbent load. -/
example {φ : ℝ} (hφ : 1 < φ) (he : φ ^ (2 + 1 : ℕ) = (1 + φ) ^ (2 : ℕ)) :
    1 ≤ smoothLambda 2 φ := by
  have h := nat_monomial_smoothness (d := 2) (j := 0) (by decide) hφ he 3 0
  norm_num at h
  linarith only [h]

private def toy : CongestionGame Bool Bool (fun _ => Bool) where
  uses _ a := {a}
  delay e n := if e then 1 + (n : ℝ) ^ 2 else 1

private def coeff (e : Bool) (j : Fin 3) : ℝ := if j = 0 ∨ (e = true ∧ j = 2) then 1 else 0

private theorem coeff_nonneg (e : Bool) (j : Fin 3) : 0 ≤ coeff e j := by
  unfold coeff
  split <;> norm_num

private theorem toy_delay (e : Bool) (n : ℕ) :
    toy.delay e n = ∑ j : Fin 3, coeff e j * (n : ℝ) ^ j.val := by
  cases e <;> norm_num [toy, coeff, Fin.sum_univ_three]

private theorem toy_cost (i : Bool) (s : Bool → Bool) :
    toy.cost i s = if s i then 1 + (toy.load s true : ℝ) ^ 2 else 1 := by
  cases h : s i <;> simp [CongestionGame.cost, toy, h]

private def cheap : Bool → Bool := fun _ => false
private def expensive : Bool → Bool := fun _ => true

private theorem cheap_nash : IsPureNash toy.cost cheap := by
  intro i a
  rw [toy_cost, toy_cost, Function.update_self]
  cases a
  · simp [cheap]
  · change (1 : ℝ) ≤ 1 + (toy.load (Function.update cheap i true) true : ℝ) ^ 2
    linarith [sq_nonneg (toy.load (Function.update cheap i true) true : ℝ)]

private theorem cheap_cost : socialCost toy.cost cheap = 2 := by
  simp [socialCost, toy_cost, cheap]

private theorem expensive_load : toy.load expensive true = 2 := by
  simp [CongestionGame.load, toy, expensive]

private theorem expensive_cost : socialCost toy.cost expensive = 10 := by
  norm_num [socialCost, toy_cost, expensive, expensive_load, Fintype.card_bool]

/-- A concrete nonzero-cost Nash and comparison profile for a genuinely quadratic game. -/
example {φ : ℝ} (hφ : 1 < φ) (he : φ ^ (2 + 1 : ℕ) = (1 + φ) ^ (2 : ℕ)) :
    (2 : ℝ) ≤ φ ^ (2 + 1 : ℕ) * 10 := by
  simpa only [cheap_cost, expensive_cost] using
    socialCost_le_of_isPureNash_of_polynomial (d := 2) toy hφ he
      coeff coeff_nonneg toy_delay cheap_nash expensive

private def cheapMass (s : Bool → Bool) : ℝ := by
  classical
  exact if s = cheap then 1 else 0

private theorem sum_cheapMass_mul (f : (Bool → Bool) → ℝ) :
    ∑ s, cheapMass s * f s = f cheap := by
  classical
  calc
    _ = cheapMass cheap * f cheap := Finset.sum_eq_single cheap
      (fun s _ hs => by simp [cheapMass, hs]) (by simp)
    _ = _ := by simp [cheapMass]

private theorem cheap_cce : IsCoarseCorrelatedEq toy.cost cheapMass 0 := by
  refine ⟨⟨fun s => ?_, ?_⟩, ?_⟩
  · classical
    unfold cheapMass
    split <;> norm_num
  · simpa only [mul_one] using sum_cheapMass_mul (fun _ => 1)
  · intro i a
    rw [sum_cheapMass_mul, sum_cheapMass_mul, add_zero]
    exact cheap_nash i a

/-- In a two-player quadratic game, the exact degree-only factor is `3^3 = 27`.
Both the pure Nash equilibrium and its point-mass coarse correlated equilibrium cost two,
against the comparison profile's independently computed cost of ten. -/
example :
    (∑ s, cheapMass s * socialCost toy.cost s) = 2 ∧
      (2 : ℝ) ≤ 27 * 10 ∧ (∑ s, cheapMass s * socialCost toy.cost s) ≤ 27 * 10 := by
  have hscale : ((↑(2 : ℕ) : ℝ) + 1) ^ (2 + 1 : ℕ) = 27 := by norm_num
  refine ⟨(sum_cheapMass_mul _).trans cheap_cost, ?_, ?_⟩
  · simpa only [cheap_cost, expensive_cost, hscale] using
      socialCost_le_degreeFactor_of_isPureNash (d := 2) toy
        (by decide) coeff coeff_nonneg toy_delay cheap_nash expensive
  · simpa only [expensive_cost, hscale] using
      expected_socialCost_le_degreeFactor_of_isCoarseCorrelatedEq (d := 2) toy
        (by decide) coeff coeff_nonneg toy_delay cheap_cce expensive

end MathlibExtTest.GameTheory.PolynomialCongestionGame
