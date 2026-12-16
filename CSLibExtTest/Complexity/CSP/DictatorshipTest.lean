/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.DictatorshipTest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Cslib.Complexity.CSP
open scoped ENNReal

namespace CSLibExtTest.DictatorshipTest

private theorem iidTuple_pure_toReal {α : Type*} [Fintype α] [DecidableEq α] (c : α) (R : ℕ)
    (t : Fin R → α) :
    ((PMF.pure c).iidTuple R t).toReal = if t = fun _ ↦ c then 1 else 0 := by
  rw [PMF.iidTuple_apply, ENNReal.toReal_prod]
  by_cases h : t = fun _ ↦ c
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [h]
    · simp [PMF.pure_apply, hi]

/-! A test with one column distribution, the point mass at `(true, false)`, for the predicate
that holds when the two labels differ. -/

private noncomputable def pointTest : DictatorshipTest Bool 2 where
  size := 1
  weight := PMF.pure 0
  column := fun _ ↦ PMF.pure ![true, false]

private def differ : Set (Fin 2 → Bool) := {y | y 0 ≠ y 1}

-- The test reads `F` at the two constant rows `(true, …, true)` and `(false, …, false)`.
open Classical in
private theorem pointTest_acceptance {R : ℕ} (F : (Fin R → Bool) → PMF Bool) :
    pointTest.acceptance differ F =
      ∑ σ, if σ ∈ differ then ∏ p, (F (fun _ ↦ ![true, false] p) (σ p)).toReal else 0 := by
  have : Subsingleton (Fin pointTest.size) := inferInstanceAs (Subsingleton (Fin 1))
  have hw : (pointTest.weight ⟨0, Nat.zero_lt_one⟩).toReal = 1 := by
    show (PMF.pure (0 : Fin 1) 0).toReal = 1
    simp
  rw [DictatorshipTest.acceptance,
    Fintype.sum_subsingleton _ (⟨0, Nat.zero_lt_one⟩ : Fin pointTest.size), hw, one_mul]
  simp only [pointTest, iidTuple_pure_toReal, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_filter]

-- Every dictator passes with probability `1`: the test has perfect completeness.
theorem pointTest_hasPerfectCompleteness : pointTest.HasPerfectCompleteness differ := by
  classical
  intro R i
  rw [pointTest_acceptance, Finset.sum_eq_single ![true, false]]
  · simp [differ]
  · intro σ _ hσ
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hσ
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ p)]
      simp [PMF.pure_apply, hp]
    · rfl
  · simp

-- The constant function `true` never passes.
example (R : ℕ) : pointTest.acceptance differ (fun _ : Fin R → Bool ↦ PMF.pure true) = 0 := by
  classical
  rw [pointTest_acceptance]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  split_ifs with hσ
  · rw [Fin.prod_univ_two]
    cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> simp_all [differ, PMF.pure_apply]
  · rfl

-- The influences of every function vanish under a point mass.
private theorem influence_pure {α : Type*} [Fintype α] (a : α) {n : ℕ} (i : Fin n)
    (g : (Fin n → α) → ℝ) : (PMF.pure a).influence i g = 0 := by
  classical
  unfold PMF.influence
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [iidTuple_pure_toReal]
  split_ifs with hx
  · subst hx
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [PMF.pure_apply, hb]
    · simp
  · simp

-- Point-mass columns make every function quasirandom, whatever `τ ≥ 0` and `δ`.
private theorem pointTest_isQuasirandom {τ : ℝ} (hτ : 0 ≤ τ) (δ : unitInterval) {R : ℕ}
    (F : (Fin R → Bool) → PMF Bool) : pointTest.IsQuasirandom τ δ F := by
  intro j _ p i
  simp only [pointTest, PMF.pure_map, influence_pure, Finset.sum_const_zero]
  exact hτ

-- So the dictators, which are quasirandom here, keep the test from any soundness below `1`.
example (s : ℝ) (hs : s < 1) : ¬pointTest.HasSoundness differ s := by
  rintro ⟨τ, hτ, δ, -, h⟩
  have h₁ := h 1 (fun z ↦ PMF.pure (z 0)) (pointTest_isQuasirandom hτ.le δ _)
  rw [pointTest_hasPerfectCompleteness 1 0] at h₁
  linarith

/-! A one-query test whose column is a uniform bit: the dictator is not quasirandom for small
`τ`. -/

private noncomputable def coin : PMF Bool := PMF.uniformFintype Bool

private noncomputable def bitTest : DictatorshipTest Bool 1 where
  size := 1
  weight := PMF.pure 0
  column := fun _ ↦ coin.map fun b ↦ ![b]

private theorem bitTest_marginal (j : Fin bitTest.size) (p : Fin 1) :
    (bitTest.column j).map (fun y ↦ y p) = coin := by
  have h : ((fun y : Fin 1 → Bool ↦ y p) ∘ fun b ↦ ![b]) = id := by
    funext b
    fin_cases p
    rfl
  simp only [bitTest, PMF.map_comp, h, PMF.map_id]

private theorem sum_fin_one (F : (Fin 1 → Bool) → ℝ) :
    ∑ x, F x = F (fun _ ↦ true) + F (fun _ ↦ false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) F (fun b ↦ F fun _ ↦ b)]
  · simp
  · intro x
    congr 1
    funext i
    fin_cases i
    rfl

private theorem coin_toReal (b : Bool) : (coin b).toReal = 1 / 2 := by
  simp [coin, PMF.uniformFintype_apply]

private theorem coin_iidTuple (x : Fin 1 → Bool) : (coin.iidTuple 1 x).toReal = 1 / 2 := by
  rw [PMF.iidTuple_apply, ENNReal.toReal_prod, Fin.prod_univ_one, coin_toReal]

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- With noise `1 - δ = 1/2`, the indicator of the dictator's label `a` becomes
-- `z ↦ [z 0 = a] / 2 + 1/4`, whose influence is `1/16`.
private theorem dictator_noisy_influence (i : Fin 1) (a : Bool) :
    coin.influence i
      (coin.noiseOp (unitInterval.symm half) fun z ↦ (PMF.pure (z 0) a).toReal) = 1 / 16 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  unfold PMF.influence PMF.noiseOp
  simp only [sum_fin_one, coin_iidTuple, coin_toReal, Fintype.sum_bool, Fin.prod_univ_one,
    unitInterval.coe_symm_eq, Function.update_self]
  cases a <;> norm_num [half, PMF.pure_apply]

-- Summed over the two labels the noisy influence is `1/8`: the dictator is
-- `(1/8, 1/2)`-quasirandom for this test, but not `(1/16, 1/2)`-quasirandom.
example : bitTest.IsQuasirandom (1 / 8) half fun z : Fin 1 → Bool ↦ PMF.pure (z 0) := by
  intro j _ p i
  simp only [bitTest_marginal, Fintype.sum_bool, dictator_noisy_influence]
  norm_num

example : ¬bitTest.IsQuasirandom (1 / 16) half fun z : Fin 1 → Bool ↦ PMF.pure (z 0) := by
  intro h
  have h₁ := h ⟨0, Nat.zero_lt_one⟩ ((PMF.mem_support_pure_iff _ _).mpr rfl) 0 0
  simp only [bitTest_marginal, Fintype.sum_bool, dictator_noisy_influence] at h₁
  norm_num at h₁

end CSLibExtTest.DictatorshipTest
