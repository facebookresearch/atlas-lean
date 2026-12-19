/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Growth-optimal constant allocation of the self-replicator model

For the self-replicator model of dynamic resource allocation with nutrient quality `E_M > 0` and
half-saturation constant `K > 0`, the growth rate at any steady state with positive growth under
a constant allocation is at most `μ*_opt = E_M / (E_M + 2 √(K E_M) + 1)`, and this value is
attained at the allocation `α*_opt = (E_M + √(K E_M)) / (E_M + 2 √(K E_M) + 1)`
(`selfReplicator_growthOptimal`).

Source: N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, "Dynamical
allocation of cellular resources as an optimal control problem: novel insights into microbial
growth strategies", PLOS Computational Biology 12 (2016), e1004802,
https://doi.org/10.1371/journal.pcbi.1004802, Methods, "Steady-state analysis of model".
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.SelfReplicator

open Set

/-- **Growth-optimal constant allocation of the self-replicator model.** In the
self-replicator model with nutrient quality `E_M > 0`, half-saturation constant `K > 0` and state
space `(0, ∞) × (0, 1)`, a steady state at a constant allocation `α ∈ (0, 1)` is a point `(p, r)`
of the state space at which both right-hand sides `(1 - r) E_M - (1 + p) (p / (K + p)) r` and
`(p / (K + p)) r (α - r)` vanish; its growth rate is `(p / (K + p)) r`. Let
`α*_opt = (E_M + √(K E_M)) / (E_M + 2 √(K E_M) + 1)` and
`μ*_opt = E_M / (E_M + 2 √(K E_M) + 1)`.

1. For every `α ∈ (0, 1)` and every steady state at allocation `α` with positive growth rate,
   the growth rate is at most `μ*_opt`.
2. There is a steady state at allocation `α*_opt` whose growth rate equals `μ*_opt`.

Source: N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, "Dynamical
allocation of cellular resources as an optimal control problem: novel insights into microbial
growth strategies", PLOS Computational Biology 12 (2016), e1004802,
https://doi.org/10.1371/journal.pcbi.1004802, Methods, "Steady-state analysis of model",
Eq. (22). -/
public theorem selfReplicator_growthOptimal (E_M K : ℝ) (hE_M : 0 < E_M) (hK : 0 < K) :
    (∀ α ∈ Ioo (0 : ℝ) 1, ∀ p r : ℝ, (p, r) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 →
      (1 - r) * E_M - (1 + p) * (p / (K + p)) * r = 0 →
      (p / (K + p)) * r * (α - r) = 0 →
      0 < (p / (K + p)) * r →
      (p / (K + p)) * r ≤ E_M / (E_M + 2 * Real.sqrt (K * E_M) + 1)) ∧
    ∃ p r : ℝ, (p, r) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 ∧
      (1 - r) * E_M - (1 + p) * (p / (K + p)) * r = 0 ∧
      (p / (K + p)) * r *
        ((E_M + Real.sqrt (K * E_M)) / (E_M + 2 * Real.sqrt (K * E_M) + 1) - r) = 0 ∧
      (p / (K + p)) * r = E_M / (E_M + 2 * Real.sqrt (K * E_M) + 1) := by
  set s := Real.sqrt (K * E_M) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (mul_pos hK hE_M)
  have hss : s ^ 2 = K * E_M := Real.sq_sqrt (mul_pos hK hE_M).le
  have hD : 0 < E_M + 2 * s + 1 := by positivity
  refine ⟨?_, ?_⟩
  · rintro α - p r ⟨hp, hr0, hr1⟩ hF hG hμ
    simp only [mem_Ioi] at hp
    have hKp : 0 < K + p := by linarith
    -- The bound needs only `F = 0`, that is `(1 - r) E_M (K + p) = (1 + p) p r`, and
    -- `(p - √(K E_M))² ≥ 0`.
    have hF' : (1 - r) * E_M * (K + p) = (1 + p) * p * r := by
      field_simp at hF
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hKp hD]
    nlinarith [sq_nonneg (p - s), hss, mul_pos hp hr0, hF', hE_M]
  · refine ⟨s, (E_M + s) / (E_M + 2 * s + 1), ⟨hs0, ?_, ?_⟩, ?_, ?_, ?_⟩
    · positivity
    · rw [div_lt_one hD]
      linarith
    · have hKs : 0 < K + s := by linarith
      field_simp
      nlinarith [hss]
    · ring
    · have hKs : 0 < K + s := by linarith
      field_simp
      nlinarith [hss]

end MathlibExt.Biology.Dynamics.SelfReplicator
