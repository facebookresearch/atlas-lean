/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ProductFormStationary

/-!
# Tests for product-form stationary measures

A birth-death network on one species (`testN`: birth `∅ → A` and death `A → ∅`)
with mass-action rates satisfies the Anderson–Cotter hypotheses, so
`productWeight_stationary_of_isComplexBalanced` gives its stationary measure
(`testStationary`). Its weights are `1 / x!` and hence summable
(`testWeight_summable`), giving its stationary distribution (`testNormalized`).
Two point evaluations (`testWeight_zero`, `testWeight_two`) pin down the weights.
A dimerization network (`testN2`: `∅ ⇌ 2A`) with a non-mass-action rate that
vanishes below two molecules exercises the `α = 2` case, with a spectator
species covering the zero-gcd case (`testStationary2`); evaluation at the odd
state `(3, 1)` (`testWeight2_odd`) exercises the floor in the denominator.
-/

namespace DomainsTest.Biology.ProductFormStationary

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.ProductFormStationaryWanted

/-- Birth-death network on one species: birth `∅ → A` and death `A → ∅`. -/
def testN : ReactionNetwork Unit (Fin 2) where
  src := fun r _ => if r = 0 then 0 else 1
  prod := fun r _ => if r = 0 then 1 else 0

/-- Reactant gcds are one: both reactions consume at most one molecule. -/
def testAlpha : Unit → ℕ := fun _ => 1

/-- Mass-action propensities. -/
def testTheta : Unit → ℕ → ℝ := fun _ z => (z : ℝ)

/-- Unit rate constants. -/
def testKappa : Fin 2 → ℝ := fun _ => 1

/-- The complex-balanced concentration. -/
def testC : Unit → ℝ := fun _ => 1

/-- The Anderson–Cotter intensities for the test network. -/
def testIntensity : Fin 2 → (Unit → ℕ) → ℝ := fun r x =>
  testKappa r * ∏ s, ∏ j ∈ Finset.range (testN.src r s / testAlpha s),
    testTheta s (x s - j * testAlpha s)

/-- The Anderson–Cotter weights for the test network. -/
noncomputable def testWeight : (Unit → ℕ) → ℝ := productWeight testAlpha testTheta testC

theorem hα_test : ∀ s, testAlpha s
    = max 1 (Finset.univ.gcd fun r => testN.src r s) := by
  intro s
  show (1 : ℕ) = max 1 (Finset.univ.gcd fun r => testN.src r ())
  decide

theorem hθzero_test : ∀ s z, z < testAlpha s → testTheta s z = 0 := by
  intro s z hz
  have hz' : z = 0 := Nat.lt_one_iff.1 hz
  subst hz'
  simp [testTheta]

theorem hθpos_test : ∀ s z, testAlpha s ≤ z → 0 < testTheta s z := by
  intro s z hz
  have hz' : 0 < z := lt_of_lt_of_le zero_lt_one hz
  exact Nat.cast_pos.mpr hz'

theorem hκ_test : ∀ r, 0 < testKappa r := by
  intro r
  simp [testKappa]

theorem hc_test : ∀ s, 0 < testC s := by
  intro s
  simp [testC]

theorem hIntensity_test : ∀ r x, testIntensity r x = testKappa r *
    ∏ s, ∏ j ∈ Finset.range (testN.src r s / testAlpha s),
      testTheta s (x s - j * testAlpha s) :=
  fun _ _ => rfl

theorem hcb_test : testN.IsComplexBalanced testKappa testC := by
  have hrate : ∀ r, testN.rate testKappa testC r = 1 := by
    intro r
    simp [ReactionNetwork.rate, testKappa, testC]
  intro z
  have e1 : ∀ (p : Fin 2 → Prop) [DecidablePred p],
      (∑ r ∈ Finset.univ.filter p, testN.rate testKappa testC r)
        = ((Finset.univ.filter p).card : ℝ) := by
    intro p _
    rw [Finset.sum_congr rfl (fun r _ => hrate r)]
    simp
  rw [e1, e1]
  have hcards : (Finset.univ.filter (fun r : Fin 2 => testN.src r = z)).card
      = (Finset.univ.filter (fun r : Fin 2 => testN.prod r = z)).card := by
    by_cases h0 : z = fun _ => 0
    · subst h0
      decide
    · by_cases h1 : z = fun _ => 1
      · subst h1
        decide
      · have hsrc01 : ∀ r : Fin 2,
            testN.src r = (fun _ => 0) ∨ testN.src r = (fun _ => 1) := by
          intro r
          by_cases hr : r = 0
          · left
            subst hr
            rfl
          · right
            apply funext
            intro s
            show (if r = 0 then (0 : ℕ) else 1) = 1
            exact ite_eq_right hr
        have hprod01 : ∀ r : Fin 2,
            testN.prod r = (fun _ => 0) ∨ testN.prod r = (fun _ => 1) := by
          intro r
          by_cases hr : r = 0
          · right
            subst hr
            rfl
          · left
            apply funext
            intro s
            show (if r = 0 then (1 : ℕ) else 0) = 0
            exact ite_eq_right hr
        have e_src : Finset.univ.filter (fun r : Fin 2 => testN.src r = z) = ∅ := by
          apply Finset.filter_false_of_mem
          intro r _ hcon
          rcases hsrc01 r with h | h
          · exact h0 (hcon.symm.trans h)
          · exact h1 (hcon.symm.trans h)
        have e_prod : Finset.univ.filter (fun r : Fin 2 => testN.prod r = z) = ∅ := by
          apply Finset.filter_false_of_mem
          intro r _ hcon
          rcases hprod01 r with h | h
          · exact h0 (hcon.symm.trans h)
          · exact h1 (hcon.symm.trans h)
        rw [e_src, e_prod]
  rw [hcards]

/-- The Anderson–Cotter weights are stationary for the birth-death network. -/
theorem testStationary :
    IsStationaryMeasure testN testIntensity testWeight :=
  (productWeight_stationary_of_isComplexBalanced testN testAlpha hα_test
    testTheta hθzero_test hθpos_test testKappa hκ_test testIntensity hIntensity_test
    testC hc_test hcb_test).1

/-- The birth-death weight at `x` is `1 ^ x () / (x ())!`. -/
theorem testWeight_eq (x : Unit → ℕ) :
    testWeight x = (1 : ℝ) ^ x () / ((x ()).factorial : ℝ) := by
  have huniq : ∀ f : Unit → ℝ, (∏ s, f s) = f () := fun f =>
    Fintype.prod_unique f
  have hfact : ∀ n : ℕ, (∏ j ∈ Finset.range n, ((n - j : ℕ) : ℝ)) = (n.factorial : ℝ) := by
    intro n
    rw [← Nat.cast_prod]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  simp only [testWeight, productWeight, huniq, testC, testAlpha, testTheta,
    Nat.div_one, one_pow, mul_one]
  rw [hfact]

/-- The birth-death weights are summable: they are `1 ^ n / n!` up to `(Unit → ℕ) ≃ ℕ`. -/
theorem testWeight_summable : Summable testWeight := by
  let e : (Unit → ℕ) ≃ ℕ :=
    { toFun := fun x => x ()
      invFun := fun n _ => n
      left_inv := fun x => funext fun ⟨⟩ => rfl
      right_inv := fun _ => rfl }
  have heq : testWeight = (fun n : ℕ => (1 : ℝ) ^ n / (n.factorial : ℝ)) ∘ ⇑e := by
    funext x
    exact testWeight_eq x
  rw [heq]
  exact (Equiv.summable_iff e).mpr (Real.summable_pow_div_factorial 1)

/-- A summable birth-death weight normalizes to a stationary distribution. -/
theorem testNormalized :
    0 < ∑' x, testWeight x ∧
      IsStationaryMeasure testN testIntensity (fun x => testWeight x / ∑' x, testWeight x) ∧
        HasSum (fun x => testWeight x / ∑' x, testWeight x) 1 :=
  (productWeight_stationary_of_isComplexBalanced testN testAlpha hα_test
    testTheta hθzero_test hθpos_test testKappa hκ_test testIntensity hIntensity_test
    testC hc_test hcb_test).2 testWeight_summable

/-- The empty state has weight one. -/
theorem testWeight_zero : testWeight (fun _ => 0) = 1 := by
  simp [testWeight, productWeight]

/-- The two-molecule state has weight one half. -/
theorem testWeight_two : testWeight (fun _ => 2) = 1 / 2 := by
  have huniq : ∀ f : Unit → ℝ, (∏ s, f s) = f () := fun f =>
    Fintype.prod_unique f
  have hden : (∏ x ∈ Finset.range 2, ((2 - x * 1 : ℕ) : ℝ)) = 2 := by
    have h1 : (∏ x ∈ Finset.range 2, ((2 - x * 1 : ℕ) : ℝ))
        = (∏ x ∈ Finset.range 1, ((2 - x * 1 : ℕ) : ℝ)) * ((2 - 1 * 1 : ℕ) : ℝ) :=
      Finset.prod_range_succ _ 1
    have h0 : (∏ x ∈ Finset.range 1, ((2 - x * 1 : ℕ) : ℝ)) = ((2 - 0 * 1 : ℕ) : ℝ) := by
      have h0' := Finset.prod_range_succ (fun x => ((2 - x * 1 : ℕ) : ℝ)) 0
      have hz : (∏ x ∈ Finset.range 0, ((2 - x * 1 : ℕ) : ℝ)) = 1 :=
        Finset.prod_range_zero _
      calc (∏ x ∈ Finset.range 1, ((2 - x * 1 : ℕ) : ℝ))
          = (∏ x ∈ Finset.range 0, ((2 - x * 1 : ℕ) : ℝ)) * ((2 - 0 * 1 : ℕ) : ℝ) := h0'
        _ = ((2 - 0 * 1 : ℕ) : ℝ) := by rw [hz, one_mul]
    have n0 : 2 - 0 * 1 = 2 := by decide
    have n1 : 2 - 1 * 1 = 1 := by decide
    rw [h1, h0, n0, n1]
    simp
  simp only [testWeight, productWeight, huniq, testC, testAlpha, testTheta, Nat.div_one, one_pow]
  rw [hden]

/-- Dimerization network `∅ ⇌ 2A` on species `0`, with species `1` never consumed. -/
def testN2 : ReactionNetwork (Fin 2) (Fin 2) where
  src := fun r s => if s = 0 then (if r = 0 then 0 else 2) else 0
  prod := fun r s => if s = 0 then (if r = 0 then 2 else 0) else 0

/-- Exponents α: two, the reactant gcd, for the dimerized species; one for the spectator, whose reactant gcd is zero. -/
def testAlpha2 : Fin 2 → ℕ := fun s => if s = 0 then 2 else 1

/-- A non-mass-action rate vanishing below two molecules, mass action on the spectator. -/
def testTheta2 : Fin 2 → ℕ → ℝ :=
  fun s z => if s = 0 then (if z < 2 then 0 else (z : ℝ)) else (z : ℝ)

/-- Unit rate constants. -/
def testKappa2 : Fin 2 → ℝ := fun _ => 1

/-- The complex-balanced concentration. -/
def testC2 : Fin 2 → ℝ := fun _ => 1

/-- The Anderson–Cotter intensities for the dimerization network. -/
def testIntensity2 : Fin 2 → (Fin 2 → ℕ) → ℝ := fun r x =>
  testKappa2 r * ∏ s, ∏ j ∈ Finset.range (testN2.src r s / testAlpha2 s),
    testTheta2 s (x s - j * testAlpha2 s)

/-- The Anderson–Cotter weights for the dimerization network. -/
noncomputable def testWeight2 : (Fin 2 → ℕ) → ℝ := productWeight testAlpha2 testTheta2 testC2

theorem hα_test2 : ∀ s, testAlpha2 s
    = max 1 (Finset.univ.gcd fun r => testN2.src r s) := by
  intro s
  fin_cases s <;> decide

theorem hθzero_test2 : ∀ s z, z < testAlpha2 s → testTheta2 s z = 0 := by
  intro s z hz
  by_cases hs : s = 0
  · subst hs
    have h2 : testAlpha2 0 = 2 := by decide
    rw [h2] at hz
    have hθ : testTheta2 0 z = (if z < 2 then (0 : ℝ) else (z : ℝ)) := by
      simp [testTheta2]
    rw [hθ, ite_eq_left hz]
  · have h1 : testAlpha2 s = 1 := by simp [testAlpha2, hs]
    rw [h1] at hz
    have hz0 : z = 0 := Nat.lt_one_iff.1 hz
    subst hz0
    simp [testTheta2, hs]

theorem hθpos_test2 : ∀ s z, testAlpha2 s ≤ z → 0 < testTheta2 s z := by
  intro s z hz
  by_cases hs : s = 0
  · subst hs
    have h2 : testAlpha2 0 = 2 := by decide
    rw [h2] at hz
    have hθ : testTheta2 0 z = (if z < 2 then (0 : ℝ) else (z : ℝ)) := by
      simp [testTheta2]
    rw [hθ, ite_eq_right (by omega)]
    exact Nat.cast_pos.mpr (by omega)
  · have h1 : testAlpha2 s = 1 := by simp [testAlpha2, hs]
    rw [h1] at hz
    have hθ : testTheta2 s z = (z : ℝ) := by simp [testTheta2, hs]
    rw [hθ]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hz)

theorem hκ_test2 : ∀ r, 0 < testKappa2 r := by
  intro r
  simp [testKappa2]

theorem hc_test2 : ∀ s, 0 < testC2 s := by
  intro s
  simp [testC2]

theorem hIntensity_test2 : ∀ r x, testIntensity2 r x = testKappa2 r *
    ∏ s, ∏ j ∈ Finset.range (testN2.src r s / testAlpha2 s),
      testTheta2 s (x s - j * testAlpha2 s) :=
  fun _ _ => rfl

theorem hcb_test2 : testN2.IsComplexBalanced testKappa2 testC2 := by
  have hrate : ∀ r, testN2.rate testKappa2 testC2 r = 1 := by
    intro r
    simp [ReactionNetwork.rate, testKappa2, testC2]
  intro z
  have e1 : ∀ (p : Fin 2 → Prop) [DecidablePred p],
      (∑ r ∈ Finset.univ.filter p, testN2.rate testKappa2 testC2 r)
        = ((Finset.univ.filter p).card : ℝ) := by
    intro p _
    rw [Finset.sum_congr rfl (fun r _ => hrate r)]
    simp
  rw [e1, e1]
  have hcards : (Finset.univ.filter (fun r : Fin 2 => testN2.src r = z)).card
      = (Finset.univ.filter (fun r : Fin 2 => testN2.prod r = z)).card := by
    by_cases h0 : z = fun _ => 0
    · subst h0
      decide
    · by_cases h1 : z = fun s => if s = 0 then 2 else 0
      · subst h1
        decide
      · have hsrc : ∀ r : Fin 2,
            testN2.src r = (fun _ => 0) ∨ testN2.src r = (fun s => if s = 0 then 2 else 0) := by
          intro r
          fin_cases r
          · left
            funext s
            fin_cases s <;> decide
          · right
            funext s
            fin_cases s <;> decide
        have hprod : ∀ r : Fin 2,
            testN2.prod r = (fun _ => 0) ∨ testN2.prod r = (fun s => if s = 0 then 2 else 0) := by
          intro r
          fin_cases r
          · right
            funext s
            fin_cases s <;> decide
          · left
            funext s
            fin_cases s <;> decide
        have e_src : Finset.univ.filter (fun r : Fin 2 => testN2.src r = z) = ∅ := by
          apply Finset.filter_false_of_mem
          intro r _ hcon
          rcases hsrc r with h | h
          · exact h0 (hcon.symm.trans h)
          · exact h1 (hcon.symm.trans h)
        have e_prod : Finset.univ.filter (fun r : Fin 2 => testN2.prod r = z) = ∅ := by
          apply Finset.filter_false_of_mem
          intro r _ hcon
          rcases hprod r with h | h
          · exact h0 (hcon.symm.trans h)
          · exact h1 (hcon.symm.trans h)
        rw [e_src, e_prod]
  rw [hcards]

/-- The Anderson–Cotter weights are stationary for the dimerization network. -/
theorem testStationary2 :
    IsStationaryMeasure testN2 testIntensity2 testWeight2 :=
  (productWeight_stationary_of_isComplexBalanced testN2 testAlpha2 hα_test2
    testTheta2 hθzero_test2 hθpos_test2 testKappa2 hκ_test2 testIntensity2 hIntensity_test2
    testC2 hc_test2 hcb_test2).1

/-- The odd state `(3, 1)` has weight one third: the `A` denominator floors `3 / 2`. -/
theorem testWeight2_odd : testWeight2 (fun s => if s = 0 then 3 else 1) = 1 / 3 := by
  have hprod : ∀ f : Fin 2 → ℝ, (∏ s, f s) = f 0 * f 1 := fun f =>
    Fin.prod_univ_two f
  have hx1 : (if (1 : Fin 2) = 0 then 3 else 1) = (1 : ℕ) := by decide
  have hα0 : testAlpha2 0 = 2 := by decide
  have hα1 : testAlpha2 1 = 1 := by decide
  have h32 : (3 : ℕ) / 2 = 1 := by decide
  have e0 : 3 - 0 * 2 = (3 : ℕ) := by decide
  have e1 : 1 - 0 * 1 = (1 : ℕ) := by decide
  have ht0 : testTheta2 0 3 = (3 : ℝ) := by
    simp [testTheta2, show ¬ (3 : ℕ) < 2 from by decide]
  have ht1 : testTheta2 1 1 = (1 : ℝ) := by
    simp [testTheta2, show (1 : Fin 2) ≠ 0 from by decide]
  simp only [testWeight2, productWeight, hprod, testC2, hα0, hα1, hx1, one_pow, ite_true]
  -- `h32` rewrites both range bounds: `simp` matches closed `Nat.div` terms by evaluation.
  simp only [h32, Finset.prod_range_one]
  show (1 / testTheta2 0 (3 - 0 * 2)) * (1 / testTheta2 1 (1 - 0 * 1)) = 1 / 3
  rw [e0, e1, ht0, ht1, div_one, mul_one]

end DomainsTest.Biology.ProductFormStationary
