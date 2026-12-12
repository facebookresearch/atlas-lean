/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FullSurplusExtraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for full surplus extraction with correlated types

Two bidders, each with two types `0` and `1`.

* The correlated prior `corrPrior`, `1/3` on each profile with equal types and `1/6` on each
  other profile, has marginals `1/2` and conditional beliefs `(2/3, 1/3)` and `(1/3, 2/3)`, which
  are linearly independent; neither is a convex combination of the other. So for the values `1`
  (type `0`) and `2` (type `1`) some dominant-strategy incentive-compatible auction, and some
  Bayesian incentive-compatible auction, extracts the full surplus.
* The uniform prior `unifPrior`, `1/4` on each profile, makes the types independent: every
  conditional belief is `(1/2, 1/2)`. They are linearly dependent, and each is a convex
  combination of the other, so for some values no dominant-strategy auction and no Bayesian
  auction extracts the full surplus.
-/

open Finset MathlibExt.GameTheory.MechanismDesign
  MathlibExt.GameTheory.MechanismDesign.FullSurplusExtraction
open MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram (sliceMass)

namespace MathlibExtTest.GameTheory.MechanismDesign.FullSurplusExtraction

/-- The types of a bidder. -/
abbrev Ty : Fin 2 → Type := fun _ => Fin 2

instance (i : Fin 2) : Unique {j : Fin 2 // j ≠ i} where
  default := ⟨1 - i, by fin_cases i <;> decide⟩
  uniq := fun ⟨j, hj⟩ => Subtype.ext (by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj)

/-- A sum over the other bidder's types. -/
theorem sum_others (i : Fin 2) (F : (∀ j : {j : Fin 2 // j ≠ i}, Ty j) → ℝ) :
    ∑ s, F s = F (fun _ => (0 : Fin 2)) + F (fun _ => (1 : Fin 2)) := by
  rw [← (Equiv.piUnique (fun j : {j : Fin 2 // j ≠ i} => Ty j)).symm.sum_comp, Fin.sum_univ_two]
  rfl

/-- A sum over all profiles. -/
theorem sum_profiles (F : (∀ j, Ty j) → ℝ) :
    ∑ θ, F θ = ∑ a : Fin 2, ∑ s, F ((Equiv.piSplitAt 0 Ty).symm (a, s)) := by
  rw [← (Equiv.piSplitAt 0 Ty).symm.sum_comp, Fintype.sum_prod_type]

/-- `1/3` on each profile with equal types and `1/6` on each other profile. -/
noncomputable def corrPrior (θ : ∀ j, Ty j) : ℝ := if θ 0 = θ 1 then 1 / 3 else 1 / 6

theorem corrPrior_join (i a c : Fin 2) :
    corrPrior ((Equiv.piSplitAt i Ty).symm (a, fun _ => c)) = if a = c then 1 / 3 else 1 / 6 := by
  fin_cases i <;> simp [corrPrior, Equiv.piSplitAt_symm_apply, eq_comm]

theorem corrPrior_nonneg (θ : ∀ j, Ty j) : 0 ≤ corrPrior θ := by
  unfold corrPrior
  split_ifs <;> norm_num

theorem sliceMass_corrPrior (i a : Fin 2) : sliceMass corrPrior i a = 1 / 2 := by
  rw [sliceMass_eq_sum, sum_others, corrPrior_join, corrPrior_join]
  fin_cases a <;> norm_num

theorem sum_corrPrior : ∑ θ, corrPrior θ = 1 := by
  rw [sum_profiles]
  have h : ∀ a, ∑ s, corrPrior ((Equiv.piSplitAt 0 Ty).symm (a, s)) = 1 / 2 := fun a =>
    (sliceMass_eq_sum corrPrior 0 a).symm.trans (sliceMass_corrPrior 0 a)
  rw [Fin.sum_univ_two, h, h]
  norm_num

theorem sliceMass_corrPrior_pos (i a : Fin 2) : 0 < sliceMass corrPrior i a := by
  rw [sliceMass_corrPrior]
  norm_num

theorem belief_corrPrior (i a c : Fin 2) :
    belief corrPrior i a (fun _ => c) = if a = c then 2 / 3 else 1 / 3 := by
  unfold belief
  rw [corrPrior_join, sliceMass_corrPrior]
  split_ifs <;> norm_num

/-- The conditional beliefs `(2/3, 1/3)` and `(1/3, 2/3)` are linearly independent. -/
theorem linearIndependent_belief_corrPrior (i : Fin 2) :
    LinearIndependent ℝ (belief corrPrior i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg (fun _ => (0 : Fin 2))
  have h1 := congrFun hg (fun _ => (1 : Fin 2))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
    belief_corrPrior] at h0 h1
  norm_num at h0 h1
  intro a
  fin_cases a <;> simp <;> linarith

/-- The value `1` in type `0` and `2` in type `1`. -/
def vals : ∀ i, Ty i → ℝ := fun _ a => (a : ℝ) + 1

/-- **Full extraction under the correlated prior.** -/
example : ∃ f, IsFeasible f ∧ IsDominantStrategyIncentiveCompatible (utility vals) f ∧
    AllocatesToHighest vals f ∧
    (∀ i si, interimUtility corrPrior (fun i θ => utility vals i (θ i)) i si f = 0) ∧
    revenue corrPrior f = fullSurplus corrPrior vals :=
  (cremer_mclean corrPrior corrPrior_nonneg sum_corrPrior sliceMass_corrPrior_pos).1
    linearIndependent_belief_corrPrior vals fun _ a => by unfold vals; positivity

/-- Each of the two conditional beliefs under the correlated prior lies outside the convex hull of
the other. -/
theorem belief_corrPrior_not_mem_convexHull (i a : Fin 2) :
    belief corrPrior i a ∉ convexHull ℝ (belief corrPrior i '' {s | s ≠ a}) := by
  have hset : {s : Ty i | s ≠ a} = {1 - a} := by
    ext s
    fin_cases a <;> fin_cases s <;> simp
  rw [hset, Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff]
  intro h
  have h0 := congrFun h (fun _ => (0 : Fin 2))
  rw [belief_corrPrior, belief_corrPrior] at h0
  fin_cases a <;> norm_num at h0

/-- **Full extraction with Bayesian incentives under the correlated prior.** -/
example : ∃ f, IsFeasible f ∧
    IsBayesIncentiveCompatible corrPrior corrPrior_nonneg sum_corrPrior
      (fun i θ => utility vals i (θ i)) f ∧
    AllocatesToHighest vals f ∧
    (∀ i si, interimUtility corrPrior (fun i θ => utility vals i (θ i)) i si f = 0) ∧
    revenue corrPrior f = fullSurplus corrPrior vals :=
  (cremer_mclean corrPrior corrPrior_nonneg sum_corrPrior sliceMass_corrPrior_pos).2.2.mp
    belief_corrPrior_not_mem_convexHull vals fun _ a => by unfold vals; positivity

/-- The uniform prior, `1/4` on each profile. -/
noncomputable def unifPrior (_ : ∀ j, Ty j) : ℝ := 1 / 4

theorem sliceMass_unifPrior (i a : Fin 2) : sliceMass unifPrior i a = 1 / 2 := by
  rw [sliceMass_eq_sum, sum_others]
  unfold unifPrior
  norm_num

theorem sum_unifPrior : ∑ θ, unifPrior θ = 1 := by
  rw [sum_profiles]
  have h : ∀ a, ∑ s, unifPrior ((Equiv.piSplitAt 0 Ty).symm (a, s)) = 1 / 2 := fun a =>
    (sliceMass_eq_sum unifPrior 0 a).symm.trans (sliceMass_unifPrior 0 a)
  rw [Fin.sum_univ_two, h, h]
  norm_num

theorem sliceMass_unifPrior_pos (i a : Fin 2) : 0 < sliceMass unifPrior i a := by
  rw [sliceMass_unifPrior]
  norm_num

theorem belief_unifPrior (i a : Fin 2) : belief unifPrior i a = fun _ => 1 / 2 := by
  funext s
  unfold belief
  rw [sliceMass_unifPrior]
  unfold unifPrior
  norm_num

/-- **No full extraction in dominant strategies under the uniform prior.** -/
example : ∃ w : ∀ i, Ty i → ℝ, (∀ i si, 0 ≤ w i si) ∧
    ¬ ∃ f, IsFeasible f ∧ IsDominantStrategyIncentiveCompatible (utility w) f ∧
      AllocatesToHighest w f ∧
      ∀ i si, interimUtility unifPrior (fun i θ => utility w i (θ i)) i si f = 0 := by
  refine (cremer_mclean unifPrior (fun _ => by unfold unifPrior; norm_num) sum_unifPrior
    sliceMass_unifPrior_pos).2.1 0 ?_
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![1, -1], ?_, 0, by simp⟩
  rw [Fin.sum_univ_two, belief_unifPrior, belief_unifPrior]
  funext s
  simp

/-- **No full extraction with Bayesian incentives under the uniform prior.** -/
example : ¬ ∀ w : ∀ i, Ty i → ℝ, (∀ i si, 0 ≤ w i si) →
    ∃ f, IsFeasible f ∧
      IsBayesIncentiveCompatible unifPrior (fun _ => by unfold unifPrior; norm_num) sum_unifPrior
        (fun i θ => utility w i (θ i)) f ∧
      AllocatesToHighest w f ∧
      (∀ i si, interimUtility unifPrior (fun i θ => utility w i (θ i)) i si f = 0) ∧
      revenue unifPrior f = fullSurplus unifPrior w := by
  rw [← (cremer_mclean unifPrior _ sum_unifPrior sliceMass_unifPrior_pos).2.2]
  intro h
  refine h 0 0 (subset_convexHull ℝ _ ⟨1, by decide, ?_⟩)
  rw [belief_unifPrior, belief_unifPrior]

/-- Bayesian incentive compatibility is a truthful Bayes–Nash equilibrium. -/
example {p : (∀ j, Ty j) → ℝ} {hp : ∀ θ, 0 ≤ p θ} {hp1 : ∑ θ, p θ = 1}
    {u : Fin 2 → (∀ j, Ty j) → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    {f : (∀ j, Ty j) → (Fin 2 → ℝ) × (Fin 2 → ℝ)} (h : IsBayesIncentiveCompatible p hp hp1 u f) :
    IsBayesNash p hp hp1 u f (fun _ => id) :=
  isBayesNash_id_iff.mpr h

end MathlibExtTest.GameTheory.MechanismDesign.FullSurplusExtraction
