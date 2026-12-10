/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TreeSwap
import Mathlib.Tactic.NormNum

/-!
# Tests for TreeSwap and the path mixture lemma

* The digits of the round `5` in base `2` with depth `3` are `1, 0, 1`.
* With depth `1`, TreeSwap plays the recommendation of its single instance on the whole history,
  for histories shorter than `M`.
* Every learner has external regret at most `M` over `M` rounds of losses in `[0, 1]`, so the path
  mixture lemma with `ε = 1` applies to TreeSwap of every learner, for `treeSwap` and for its
  learner, and so does its expected form.
-/

@[expose] public section

open MathlibExt.GameTheory.Regret MeasureTheory

namespace MathlibExtTest.GameTheory.TreeSwap

/-- The base-`2` digits of `5 = 101₂` at depth `3`. -/
example : treeSwapDigit 2 3 5 0 = 1 ∧ treeSwapDigit 2 3 5 1 = 0 ∧ treeSwapDigit 2 3 5 2 = 1 := by
  simp only [treeSwapDigit_eq (le_refl 2), treeSwapBlockSize]
  norm_num

/-- With depth `1`, TreeSwap plays its single instance's recommendation on the whole history. -/
example {K Ξ : Type*} [Fintype K] (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (M : ℕ)
    (seed : Fin 1 → ℕ → Ξ) (history : List (K → ℝ)) (hlen : history.length < M) (a : K) :
    (treeSwapLearner A M 1 le_rfl seed history).weights a = (A (seed 0 0) history).weights a := by
  have hfb : treeSwapFeedback M 1 0 history = history := by
    apply List.ext_getElem
    · simp [treeSwapFeedback, treeSwapBlockSize, Nat.mod_eq_of_lt hlen]
    · intro j h1 h2
      have hb : treeSwapBlockSize M 1 0 = 1 := by simp [treeSwapBlockSize]
      have hr0 : history.length / treeSwapRestartSize M 1 0 = 0 := by
        simp [treeSwapRestartSize, Nat.div_eq_of_lt hlen]
      simp only [treeSwapFeedback, List.getElem_ofFn]
      funext a'
      rw [Fin.sum_univ_eq_sum_range (fun i => (history.getD (history.length /
        treeSwapRestartSize M 1 0 * treeSwapRestartSize M 1 0 + j * treeSwapBlockSize M 1 0 + i)
          0) a') (treeSwapBlockSize M 1 0)]
      rw [hb, hr0]
      simp [List.getD_eq_getElem?_getD, h2]
  have hs : history.length / treeSwapRestartSize M 1 0 = 0 := by
    simp [treeSwapRestartSize, Nat.div_eq_of_lt hlen]
  rw [treeSwapLearner_weights, Fin.sum_univ_one, hfb, hs]
  simp

-- Every learner has external regret at most `M` over `M` rounds of losses in `[0, 1]`.
theorem externalRegret_le_length {K Ξ : Type*} [Fintype K] [Nonempty K] {F : Set (K → ℝ)}
    (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (M : ℕ) (ξ : Ξ) (ls : Fin M → K → ℝ)
    (hls : ∀ j, ls j ∈ F) :
    externalRegret (fun j : Fin M => (A ξ ((List.ofFn ls).take j)).weights) ls ≤ 1 * M := by
  unfold externalRegret expectedLoss
  have h1 : ∑ j : Fin M, ∑ a, (A ξ ((List.ofFn ls).take j)).weights a * ls j a ≤
      ∑ _j : Fin M, (1 : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ a, (A ξ ((List.ofFn ls).take j)).weights a * ls j a ≤
          ∑ a, (A ξ ((List.ofFn ls).take j)).weights a * 1 :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hLoss _ (hls j) a).2 ((A _ _).nonneg a)
      _ = 1 := by simp
  have h2 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (cumulativeLoss ls) :=
    Finset.le_inf' _ _ fun a _ => Finset.sum_nonneg fun j _ => (hLoss _ (hls j) a).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  linarith

/-- The path mixture lemma with `ε = 1` for the learner of TreeSwap of every learner. -/
example {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {F : Set (K → ℝ)}
    (hF : Convex ℝ F) (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (seed : Fin 3 → ℕ → Ξ)
    (loss : Fin 5 → K → ℝ) (hloss : ∀ t, loss t ∈ F) :
    swapRegret (fun t : Fin 5 => ⇑(treeSwapLearner A 2 3 (by norm_num) seed
      ((List.ofFn loss).take t)).weights) loss ≤ 5 * (1 + 3 / 3) := by
  have h := treeSwapLearner_swapRegret_le hF hLoss A (le_refl 2) (by norm_num : 1 ≤ 3)
    (by norm_num) (by norm_num) (externalRegret_le_length hLoss A 2) seed loss hloss
  norm_num at h ⊢
  linarith

/-- The path mixture lemma with `ε = 1` for `treeSwap` of every external-regret learner. -/
example {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [MeasurableSpace Ξ]
    {F : Set (K → ℝ)} (hF : Convex ℝ F) (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (R : ℕ → ℝ) (hA : HasExpectedExternalRegret F A μ R) (M d T : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d)
    (hTmin : M ^ (d - 1) ≤ T) (hTmax : T ≤ M ^ d) (seed : Fin d → ℕ → Ξ) (loss : Fin T → K → ℝ)
    (hloss : ∀ t, loss t ∈ F) :
    swapRegret (fun t : Fin T =>
        ⇑((treeSwap F hF hLoss A μ R hA M d T hM hd
          (le_trans (Nat.one_le_pow _ _ (by omega)) hTmin) hTmax).1 seed
          ((List.ofFn loss).take t)).weights) loss ≤ T * (1 + 3 / d) :=
  treeSwap_swapRegret_le F hF hLoss A μ R hA M d T hM hd hTmin hTmax 1
    (externalRegret_le_length hLoss A M) seed loss hloss

/-- The expected form with `ε = 1`, for every law of the seed bank. -/
example {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [MeasurableSpace Ξ]
    {F : Set (K → ℝ)} (hF : Convex ℝ F) (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (R : ℕ → ℝ) (hA : HasExpectedExternalRegret F A μ R) (M d T : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d)
    (hTmin : M ^ (d - 1) ≤ T) (hTmax : T ≤ M ^ d) (ν : Measure (Fin d → ℕ → Ξ))
    [IsProbabilityMeasure ν] :
    HasExpectedSwapRegret F (treeSwap F hF hLoss A μ R hA M d T hM hd
      (le_trans (Nat.one_le_pow _ _ (by omega)) hTmin) hTmax).1 ν T (1 + 3 / d) :=
  treeSwap_hasExpectedSwapRegret F hF hLoss A μ R hA M d T hM hd hTmin hTmax 1
    (externalRegret_le_length hLoss A M) ν

end MathlibExtTest.GameTheory.TreeSwap
