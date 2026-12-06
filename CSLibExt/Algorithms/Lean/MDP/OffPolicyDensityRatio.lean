/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy

/-!
# Discounted state-action density ratio

The denominator is the data mass on state-action pairs, not necessarily the discounted
occupancy of a behavior policy. In a finite MDP, coverage means that every pair with zero data
mass also has zero target occupancy. With the ratio set to zero on zero data mass, a bound on
the ratio alone does not imply coverage.

This is the finite counting-measure form of the population identity in Uehara, Huang and Jiang,
[*Minimax Weight and Q-Function Learning for Off-Policy Evaluation*][uehara2020], PMLR 119 (2020),
§2, equations (1)–(2), and §4, equation (4) and the identity immediately after it. See also §4,
Assumptions 1–2 and footnote 4. The identity needs no sampling assumption.

[uehara2020]: https://proceedings.mlr.press/v119/uehara20a/uehara20a.pdf
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- The normalized discounted state-action occupancy of the target policy `π` from `μ`, divided
by the data mass at the pair. At zero data mass the ratio is zero by real division's convention. -/
noncomputable def offPolicyDensityRatio (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A → ℝ) (hπ : IsRowStochastic π) (μ : S → ℝ)
    (dataMass : S × A → ℝ) (p : S × A) : ℝ :=
  occupancy M γ hM hγ0 hγ1 π hπ μ p / dataMass p

/-- If every pair with zero data mass also has zero target occupancy, the normalized return
(`1 - γ` times the initial-mass-weighted policy value) equals the sum of the rewards weighted by
the data mass times the density ratio. If `μ` and `dataMass` are probability masses and
`M.reward s a` is the conditional mean reward at `(s, a)` under the common reward law, the
right-hand side is the expected ratio-weighted reward under the data law. -/
theorem normalizedReturn_eq_sum_offPolicyDensityRatio {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) (μ : S → ℝ) (dataMass : S × A → ℝ)
    (hcover : ∀ p, dataMass p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) :
    (1 - γ) * (∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s) =
      ∑ p, dataMass p * offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ dataMass p *
        M.reward p.1 p.2 := by
  rw [sum_mul_stochPolicyValue hM hγ0 hγ1 hπ μ, ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr hγ1.ne'), one_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : dataMass p = 0
  · simp [hp, hcover p hp]
  · rw [offPolicyDensityRatio, mul_comm (dataMass p), div_mul_cancel₀ _ hp]

end Cslib.Algorithms.Lean.MarkovDecision
