/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.EmpiricalDeviationsMixed

open Finset
open MathlibExt.GameTheory.EmpiricalDeviations
open MathlibExt.GameTheory.EmpiricalJointLaw
open MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.Regret
open scoped BigOperators

namespace MathlibExtTest.EmpiricalDeviationsMixed

/-! ### Conditional gains on a two-round matching history

Player `0` pays `1` when its action differs from player `1`'s; player `1` pays nothing. The
history `(0, 1), (1, 0)` mismatches twice. -/

/-- Costs of the matching game. -/
noncomputable def matchCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then (if s 0 = s 1 then 0 else 1) else 0

/-- The mismatched history `(0, 1), (1, 0)`. -/
def mism : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]

/-- Unconditional versus conditional gain: the switch `0 → 1` gains `1/2` unconditionally and
`1` conditionally on the recommendation `0`, which has probability `1/2`. -/
example : marginal (empirical mism) 0 0 = 1 / 2 ∧
    ∑ s, empirical mism s * switchGain matchCost 0 0 1 s = 1 / 2 ∧
    condGain matchCost (empirical mism) 0 0 1 = 1 := by
  have h1 : ∑ s, empirical mism s * switchGain matchCost 0 0 1 s = 1 / 2 := by
    rw [← condRegret_div_eq]
    simp [condRegret, switchGain, matchCost, mism, Fin.sum_univ_two]
  have hc : #{t | mism t 0 = 0} = 1 := by decide
  have h2 : marginal (empirical mism) 0 0 = 1 / 2 := by
    rw [marginal_empirical, hc]
    norm_num
  refine ⟨h2, h1, ?_⟩
  rw [condGain, h1, h2]
  norm_num

/-- The point mass at `(0, 0)`. -/
noncomputable def pointMass00 : (Fin 2 → Fin 2) → ℝ := Pi.single ![0, 0] 1

/-- A recommendation of probability zero carries no unconditional gain: under the point mass at
`(0, 0)`, player `0` is never told `1`. -/
example (k : Fin 2) :
    ∑ s, pointMass00 s * switchGain matchCost 0 1 k s = 0 := by
  refine sum_mul_switchGain_eq_zero_of_marginal_eq_zero (cost := matchCost)
    (ψ := pointMass00) (fun s => ?_) 0 1 k ?_
  · rw [pointMass00, Pi.single_apply]
    split_ifs <;> norm_num
  · simp [marginal, pointMass00, Pi.single_apply]

/-- The point masses at the realized actions average to the empirical distribution. -/
example : (𝔼 t, productDist fun i => diracPlay mism i t) = empirical mism :=
  expect_productDist_diracPlay mism

/-- The point mass at `(0, 0)` is a correlated equilibrium of the matching game, checked through
conditional gains: the recommendations of positive probability are `0` for both players, and the
recommendation `1` has probability zero and imposes nothing. -/
example : IsCorrelatedEq matchCost pointMass00 0 := by
  have hψ : IsDistribution pointMass00 := by
    refine ⟨fun s => ?_, ?_⟩
    · rw [pointMass00, Pi.single_apply]
      split_ifs <;> norm_num
    · simp [pointMass00]
  have hmarg : ∀ i (j : Fin 2), marginal pointMass00 i j = if j = 0 then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [marginal, pointMass00, Pi.single_apply]
  refine (isCorrelatedEq_zero_iff_condGain pointMass00).2 ⟨hψ, fun i j k hpos => ?_⟩
  have hj : j = 0 := by
    by_contra hj
    simp [hmarg, hj] at hpos
  subst hj
  rw [condGain, hmarg]
  simp only [↓reduceIte, div_one]
  have : ∀ s, pointMass00 s * switchGain matchCost i 0 k s =
      if s = ![0, 0] then switchGain matchCost i 0 k ![0, 0] else 0 := fun s => by
    rw [pointMass00, Pi.single_apply]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl fun s _ => this s, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  fin_cases i <;> fin_cases k <;> simp [switchGain, matchCost]

/-- The expected losses against the point masses of a history are its counterfactual losses. -/
example : mixedLoss matchCost (fun t l => diracPlay mism l t) 0 = inducedLoss matchCost mism 0 :=
  mixedLoss_diracPlay mism 0

/-! ### Genuinely mixed play: one round of uniform mixing

In one round both players mix uniformly. Player `0`'s expected loss is `1/2` whatever it plays,
so no remapping gains anything: the product law is an exact correlated equilibrium in both
models, and a coarse correlated equilibrium. -/

/-- Both players mix uniformly in the single round. -/
noncomputable def unif : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / 2

private theorem sum_fin_two_pi (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ s, f s = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
  rw [← add_assoc]
  rfl

/-- Against uniform mixing, every action of player `0` has expected loss `1/2`, and player `1`
pays nothing. -/
theorem mixedLoss_unif (i a : Fin 2) :
    mixedLoss matchCost unif i 0 a = if i = 0 then 1 / 2 else 0 := by
  simp only [mixedLoss, pureCost, othersWeight, unif, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [sum_fin_two_pi]
  fin_cases i <;> fin_cases a <;> simp [matchCost]

/-- With constant expected losses, swap regret vanishes. -/
theorem swapRegret_unif (i : Fin 2) :
    swapRegret (fun t => unif t i) (mixedLoss matchCost unif i) = 0 := by
  have h : mixedLoss matchCost unif i = fun _ _ => if i = 0 then 1 / 2 else 0 := by
    funext t a
    rw [Subsingleton.elim t 0, mixedLoss_unif]
  rw [h]
  simp only [swapRegret, expectedLoss, unif, Fin.sum_univ_two, Finset.univ_unique,
    Finset.sum_singleton]
  rw [Finset.inf'_const]
  ring

/-- **Theorem 4.12 on genuinely mixed play:** the product of the uniform strategies is an exact
correlated equilibrium in the all-map model. -/
theorem isSwitchingCorrelatedEq_unif :
    IsSwitchingCorrelatedEq matchCost (𝔼 t, productDist (unif t)) fun _ => 0 := by
  refine (isSwitchingCorrelatedEq_expect_productDist_iff_swapRegret (fun _ _ _ => ?_)
    (fun _ _ => ?_) _).2 fun i => ?_
  · simp [unif]
  · simp [unif]
  · rw [swapRegret_unif]; simp

/-- The same law in the one-switch model, through swap regret. -/
example : IsCorrelatedEq matchCost (𝔼 t, productDist (unif t)) 0 := by
  refine isCorrelatedEq_expect_productDist_of_swapRegret_le (fun _ _ _ => ?_) (fun _ _ => ?_)
    fun i => ?_
  · simp [unif]
  · simp [unif]
  · rw [swapRegret_unif]; simp

/-- From the one-switch model back to swap regret, with the factor `|Sᵢ| = 2`. -/
example (h : IsCorrelatedEq matchCost (𝔼 t, productDist (unif t)) 0) :
    swapRegret (fun t => unif t 0) (mixedLoss matchCost unif 0) ≤ 1 * (2 * 0) := by
  simpa using swapRegret_mixed_le_of_isCorrelatedEq_expect_productDist h 0

/-- External regret, at most swap regret, makes the law a coarse correlated equilibrium. -/
example : IsCoarseCorrelatedEq matchCost (𝔼 t, productDist (unif t)) 0 := by
  have hσ0 : ∀ t i a, 0 ≤ unif t i a := fun _ _ _ => by simp [unif]
  have hσ1 : ∀ t i, ∑ a, unif t i a = 1 := fun _ _ => by simp [unif]
  refine (isCoarseCorrelatedEq_expect_productDist_iff_externalRegret hσ0 hσ1 0).2 fun i => ?_
  have := externalRegret_le_swapRegret (fun t => unif t i) (mixedLoss matchCost unif i)
    fun t => (isSimplex_iff _).2 ⟨hσ0 t i, hσ1 t i⟩
  rw [swapRegret_unif] at this
  simpa using this

/-- The total expected gain of exchanging player `0`'s actions is `T = 1` times its gain under
the averaged law, and both vanish. -/
example : ∑ t, ∑ a, unif t 0 a * (mixedLoss matchCost unif 0 t a -
      mixedLoss matchCost unif 0 t (![1, 0] a)) =
    (1 : ℕ) * ∑ s, (𝔼 t, productDist (unif t)) s * mapGain matchCost 0 ![1, 0] s ∧
    ∑ t, ∑ a, unif t 0 a * (mixedLoss matchCost unif 0 t a -
      mixedLoss matchCost unif 0 t (![1, 0] a)) = 0 := by
  refine ⟨sum_sum_mul_sub_mixedLoss_eq matchCost unif 0 ![1, 0], ?_⟩
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, mixedLoss_unif]
  simp

/-! ### Theorem 4.12 and its exact forms -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)] {cost : ι → (∀ i, S i) → ℝ}

/-- Blum and Mansour, Theorem 4.12, at swap regret `R`: error `R / T` in the all-map model, for
every player. -/
example {T : ℕ} [NeZero T] {σ : Fin T → ∀ i, S i → ℝ} (hσ0 : ∀ t i a, 0 ≤ σ t i a)
    (hσ1 : ∀ t i, ∑ a, σ t i a = 1) {R : ℝ}
    (h : ∀ i, swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ R) :
    IsSwitchingCorrelatedEq cost (𝔼 t, productDist (σ t)) fun _ => R / T := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  refine (isSwitchingCorrelatedEq_expect_productDist_iff_swapRegret hσ0 hσ1 _).2 fun i => ?_
  rw [mul_div_cancel₀ _ hT]
  exact h i

/-- The same in the one-switch model. -/
example {T : ℕ} [NeZero T] {σ : Fin T → ∀ i, S i → ℝ} (hσ0 : ∀ t i a, 0 ≤ σ t i a)
    (hσ1 : ∀ t i, ∑ a, σ t i a = 1) {R : ℝ}
    (h : ∀ i, swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ R) :
    IsCorrelatedEq cost (𝔼 t, productDist (σ t)) (R / T) := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  refine isCorrelatedEq_expect_productDist_of_swapRegret_le hσ0 hσ1 fun i => ?_
  rw [mul_div_cancel₀ _ hT]
  exact h i

/-- The all-map form of the mixed identity, at zero error. -/
example {T : ℕ} [NeZero T] (σ : Fin T → ∀ i, S i → ℝ) (i : ι) :
    swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ 0 ↔
      ∀ δ : S i → S i,
        ∑ s, (𝔼 t, productDist (σ t)) s * mapGain cost i δ s ≤ 0 := by
  simpa using swapRegret_mixed_le_iff (cost := cost) σ i 0

/-- At zero error, the averaged law is a correlated equilibrium iff all internal regrets are
nonpositive. -/
example {T : ℕ} [NeZero T] {σ : Fin T → ∀ i, S i → ℝ} (hσ0 : ∀ t i a, 0 ≤ σ t i a)
    (hσ1 : ∀ t i, ∑ a, σ t i a = 1) :
    IsCorrelatedEq cost (𝔼 t, productDist (σ t)) 0 ↔
      ∀ i, internalRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ 0 := by
  simpa using isCorrelatedEq_expect_productDist_iff_internalRegret (cost := cost) hσ0 hσ1 0

/-- External regret and the averaged law, at error `ε`. -/
example {T : ℕ} [NeZero T] {σ : Fin T → ∀ i, S i → ℝ} (hσ0 : ∀ t i a, 0 ≤ σ t i a)
    (hσ1 : ∀ t i, ∑ a, σ t i a = 1) (ε : ℝ)
    (h : ∀ i, externalRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * ε) :
    IsCoarseCorrelatedEq cost (𝔼 t, productDist (σ t)) ε :=
  (isCoarseCorrelatedEq_expect_productDist_iff_externalRegret hσ0 hσ1 ε).2 h

end MathlibExtTest.EmpiricalDeviationsMixed
