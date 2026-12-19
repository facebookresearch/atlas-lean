/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Count
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

namespace WantedExt.Probability.DoublyAdaptiveBiasedCoinDesignWanted

public noncomputable def allocationProportion (Outcome : Type*)
    (history : List (Bool × Outcome)) : ℝ :=
  ((history.map Prod.fst).count true : ℝ) / (history.length : ℝ)

public theorem allocationProportion_mem_Ioo (Outcome : Type*)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (burnIn : List (Bool × Outcome))
    (hLength : burnIn.length = 2 * m₀)
    (hCount : (burnIn.map Prod.fst).count true = m₀)
    (continuation : List (Bool × Outcome)) :
    allocationProportion Outcome (burnIn ++ continuation) ∈ Set.Ioo 0 1 := by
  have hm : (0 : ℝ) < m₀ := by exact_mod_cast (show 0 < m₀ by omega)
  have hc : (((continuation.map Prod.fst).count true : ℕ) : ℝ) ≤
      (continuation.length : ℝ) := by
    exact_mod_cast (show (continuation.map Prod.fst).count true ≤ continuation.length from
      List.length_map Prod.fst ▸ List.count_le_length)
  simp only [allocationProportion, List.map_append, List.count_append, hCount,
    List.length_append, hLength, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · exact div_pos (by positivity) (by positivity)
  · apply (div_lt_one (by positivity)).2
    linarith

public theorem allocationProportion_mem_Icc (Outcome : Type*)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (burnIn : List (Bool × Outcome))
    (hLength : burnIn.length = 2 * m₀)
    (hCount : (burnIn.map Prod.fst).count true = m₀)
    (continuation : List (Bool × Outcome)) :
    allocationProportion Outcome (burnIn ++ continuation) ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (allocationProportion_mem_Ioo Outcome m₀ hm₀ burnIn
    hLength hCount continuation)

public noncomputable def postBurnInProportion (Outcome : Type*)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (burnIn : List (Bool × Outcome))
    (hLength : burnIn.length = 2 * m₀)
    (hCount : (burnIn.map Prod.fst).count true = m₀)
    (continuation : List (Bool × Outcome)) : Set.Icc (0 : ℝ) 1 :=
  ⟨allocationProportion Outcome (burnIn ++ continuation),
    allocationProportion_mem_Icc Outcome m₀ hm₀ burnIn hLength hCount continuation⟩

/-- **Hu–Zhang doubly adaptive biased coin design.** Fix abstract parameter and outcome
spaces `Θ` and `Outcome`, a real tuning parameter `γ ≥ 0`, a target allocation
`ρ : Θ → (0, 1)`, and an estimator from finite histories of assignments and outcomes to `Θ`.
Here `true` denotes arm A and `false` arm B. Fix a burn-in history of length `2 * m₀`
containing `m₀ ≥ 1` assignments to each arm, in any order.
The design consists of an allocation function `g : [0, 1] → (0, 1) → [0, 1]` and a
conditional assignment distribution for each continuation of the burn-in history.
The function satisfies `g(0, y) = 1`, `g(1, y) = 0`, and, for `0 < x < 1`,
`g(x, y) = y * (y / x)^γ / (y * (y / x)^γ + (1 - y) * ((1 - y) / (1 - x))^γ)`.
For the accrued history `h`, put `n = h.length`, `N_A(n) = (h.map Prod.fst).count true`,
`X_n = N_A(n) / n`, `θ̂_n = estimate h`, and `ρ̂_n = ρ(θ̂_n)`.
Given this history, the distribution for subject `n + 1` assigns arm A probability
`g(X_n, ρ̂_n)`. No distributional restriction on responses is imposed.

Source: F. Hu and L.-X. Zhang, "Asymptotic properties of doubly adaptive biased coin
designs for multitreatment clinical trials", The Annals of Statistics 32(1) (2004),
268–301, Section 2, https://doi.org/10.1214/aos/1079120137.

Source: F. Hu and W. F. Rosenberger, The Theory of Response-Adaptive Randomization in
Clinical Trials, Wiley (2006), Chapter 5, https://doi.org/10.1002/047005588X. -/
public def_wanted doubly_adaptive_biased_coin_design
    (Θ Outcome : Type*) (γ : ℝ) (hγ : 0 ≤ γ)
    (ρ : Θ → Set.Ioo (0 : ℝ) 1) (estimate : List (Bool × Outcome) → Θ)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (burnIn : List (Bool × Outcome))
    (hLength : burnIn.length = 2 * m₀)
    (hCount : (burnIn.map Prod.fst).count true = m₀) :
    {design :
        (Set.Icc (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) ×
        (List (Bool × Outcome) → PMF Bool) //
      (∀ (x : Set.Icc (0 : ℝ) 1) (y : Set.Ioo (0 : ℝ) 1),
        (x : ℝ) = 0 → (design.1 x y : ℝ) = 1) ∧
      (∀ (x : Set.Icc (0 : ℝ) 1) (y : Set.Ioo (0 : ℝ) 1),
        (x : ℝ) = 1 → (design.1 x y : ℝ) = 0) ∧
      (∀ (x : Set.Icc (0 : ℝ) 1) (y : Set.Ioo (0 : ℝ) 1),
        (x : ℝ) ∈ Set.Ioo 0 1 →
          (design.1 x y : ℝ) =
            (y : ℝ) * ((y : ℝ) / (x : ℝ)) ^ γ /
              ((y : ℝ) * ((y : ℝ) / (x : ℝ)) ^ γ +
                (1 - (y : ℝ)) * ((1 - (y : ℝ)) / (1 - (x : ℝ))) ^ γ)) ∧
      ∀ continuation : List (Bool × Outcome),
        ((design.2 continuation) true).toReal =
          (design.1
            (postBurnInProportion Outcome m₀ hm₀ burnIn hLength hCount continuation)
            (ρ (estimate (burnIn ++ continuation))) : ℝ)}

end WantedExt.Probability.DoublyAdaptiveBiasedCoinDesignWanted
