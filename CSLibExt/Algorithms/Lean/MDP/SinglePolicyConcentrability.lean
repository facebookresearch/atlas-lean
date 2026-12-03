/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy

/-!
# Single-policy concentrability coefficient

For one stationary deterministic policy in a finite discounted MDP, the concentrability
coefficient is the largest ratio of its normalized discounted state-action occupancy mass to the
batch data mass. This is Definition 1 of Rashidinejad, Zhu, Ma, Jiao and Russell,
*Bridging Offline Reinforcement Learning and Imitation Learning: A Tale of Pessimism*
([NeurIPS 2021](https://proceedings.neurips.cc/paper/2021/file/60ce36723c17bbac504f2ef4c8a46995-Paper.pdf),
§2.3). Extended nonnegative real division specifies the boundary cases left open there: `0 / 0`
is `0`, and positive mass divided by zero is `⊤`.

A finite constant bounds the coefficient exactly when it pointwise dominates the target occupancy
by that multiple of the data masses. This equivalence is restricted to finite constants: `⊤ * 0`
is `0`, so an infinite bound on the ratios does not imply pointwise domination at an uncovered
pair. On the finite state-action space the coefficient is finite exactly when the data cover the
target occupancy's support, and it is `1` exactly when the two probability masses agree.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- The single-policy concentrability coefficient: the finite supremum of the normalized
occupancy-to-data mass ratios of `π` from `ρ`, with `0 / 0 = 0` and `x / 0 = ⊤` for `x > 0`. -/
noncomputable def singlePolicyConcentrability (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (ρ : PMF S) (μ : PMF (S × A)) : ℝ≥0∞ :=
  Finset.univ.sup fun p => ENNReal.ofReal (occupancy M γ hM hγ0 hγ1 (detPolicy π)
    (isRowStochastic_detPolicy π) (fun s => (ρ s).toReal) p) / μ p

variable {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (π : S → A) (ρ : PMF S) (μ : PMF (S × A))

/-- A finite `C` bounds the single-policy concentrability coefficient if and only if at every
state-action pair the target occupancy mass is at most `C` times the data mass. -/
theorem singlePolicyConcentrability_le_iff {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    singlePolicyConcentrability M γ hM hγ0 hγ1 π ρ μ ≤ C ↔
      ∀ p, ENNReal.ofReal (occupancy M γ hM hγ0 hγ1 (detPolicy π) (isRowStochastic_detPolicy π)
        (fun s => (ρ s).toReal) p) ≤ C * μ p := by
  simp only [singlePolicyConcentrability, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun p => ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl (μ.apply_ne_top p))

/-- The single-policy concentrability coefficient is finite if and only if every pair with zero
data mass also has zero target occupancy mass. -/
theorem singlePolicyConcentrability_lt_top_iff :
    singlePolicyConcentrability M γ hM hγ0 hγ1 π ρ μ < ⊤ ↔
      ∀ p, μ p = 0 → ENNReal.ofReal (occupancy M γ hM hγ0 hγ1 (detPolicy π)
        (isRowStochastic_detPolicy π) (fun s => (ρ s).toReal) p) = 0 := by
  simp only [singlePolicyConcentrability, Finset.sup_lt_iff bot_lt_top, Finset.mem_univ,
    true_implies]
  refine forall_congr' fun p => ?_
  rw [lt_top_iff_ne_top, Ne, ENNReal.div_eq_top]
  simp only [ENNReal.ofReal_ne_top, false_and, or_false]
  constructor
  · intro h hp
    by_contra hd
    exact h ⟨hd, hp⟩
  · rintro h ⟨hd, hp⟩
    exact hd (h hp)

/-- The single-policy concentrability coefficient is `1` if and only if the data mass equals the
normalized target occupancy mass at every state-action pair. -/
theorem singlePolicyConcentrability_eq_one_iff :
    singlePolicyConcentrability M γ hM hγ0 hγ1 π ρ μ = 1 ↔
      ∀ p, ENNReal.ofReal (occupancy M γ hM hγ0 hγ1 (detPolicy π) (isRowStochastic_detPolicy π)
        (fun s => (ρ s).toReal) p) = μ p := by
  let d (p : S × A) := ENNReal.ofReal (occupancy M γ hM hγ0 hγ1 (detPolicy π)
    (isRowStochastic_detPolicy π) (fun s => (ρ s).toReal) p)
  change singlePolicyConcentrability M γ hM hγ0 hγ1 π ρ μ = 1 ↔ ∀ p, d p = μ p
  have hle : singlePolicyConcentrability M γ hM hγ0 hγ1 π ρ μ ≤ 1 ↔ ∀ p, d p ≤ μ p := by
    simpa only [one_mul] using
      (singlePolicyConcentrability_le_iff hM hγ0 hγ1 π ρ μ ENNReal.one_ne_top)
  constructor
  · intro h p
    have hρ : ∑ s, (ρ s).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun s _ => ρ.apply_ne_top s,
        ← tsum_fintype (L := .unconditional _), ρ.tsum_coe, ENNReal.toReal_one]
    have hd : ∑' q, d q = 1 := by
      rw [tsum_fintype (L := .unconditional _)]
      unfold d
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ =>
        occupancy_nonneg hM hγ0 hγ1 (isRowStochastic_detPolicy π)
          (fun _ => ENNReal.toReal_nonneg) q),
        sum_occupancy hM hγ0 hγ1 (isRowStochastic_detPolicy π) hρ, ENNReal.ofReal_one]
    have hdom := hle.mp h.le
    refine (hdom p).antisymm (le_of_not_gt fun hlt => ?_)
    have hsum := ENNReal.tsum_lt_tsum (by rw [hd]; exact ENNReal.one_ne_top) hdom hlt
    rw [hd, μ.tsum_coe] at hsum
    exact lt_irrefl _ hsum
  · intro h
    refine le_antisymm (hle.mpr fun p => (h p).le) ?_
    obtain ⟨p, hp⟩ := μ.support_nonempty
    unfold singlePolicyConcentrability
    refine Finset.le_sup_of_le (Finset.mem_univ p) ?_
    change 1 ≤ d p / μ p
    rw [h p, ENNReal.div_self ((μ.mem_support_iff p).mp hp) (μ.apply_ne_top p)]

end Cslib.Algorithms.Lean.MarkovDecision
