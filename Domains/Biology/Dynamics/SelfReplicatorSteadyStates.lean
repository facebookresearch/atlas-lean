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
# Steady states of the self-replicator model at constant allocation

For the self-replicator model of dynamic resource allocation, with nutrient quality `E_M > 0`,
half-saturation constant `K > 0` and a constant allocation `α ∈ (0, 1)`, the right-hand sides
`(1 - r) E_M - (1 + p) (p / (K + p)) r` and `(p / (K + p)) r (α - r)` vanish at the
precursor-free point `(0, 1)`, outside the state space `(0, ∞) × (0, 1)`, and at an explicit
point `(p*, α)` of the state space with positive growth rate (`selfReplicator_steadyStates`).

Source: N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, "Dynamical
allocation of cellular resources as an optimal control problem: novel insights into microbial
growth strategies", PLOS Computational Biology 12 (2016), e1004802,
https://doi.org/10.1371/journal.pcbi.1004802, Methods, "Steady-state analysis of model".
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.SelfReplicator

open Set

/-- **Steady states of the self-replicator model at constant allocation.** In the
self-replicator model with nutrient quality `E_M > 0`, half-saturation constant `K > 0`, state
space `(0, ∞) × (0, 1)` and a constant allocation `α ∈ (0, 1)`, write the right-hand sides as
`F p r = (1 - r) E_M - (1 + p) (p / (K + p)) r` and `G p r = (p / (K + p)) r (α - r)`, and the
growth rate as `μ p r = (p / (K + p)) r`.

1. At `(p, r) = (0, 1)`, which lies outside the state space, `F` and `G` vanish and the growth
   rate is `0`.
2. With `p* = ((1 - α) E_M - α + √(((1 - α) E_M - α)² + 4 α (1 - α) E_M K)) / (2 α)`, the
   point `(p*, α)` lies in the state space, `F` and `G` vanish there, and the growth rate
   `μ p* α` is positive.

Source: N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, "Dynamical
allocation of cellular resources as an optimal control problem: novel insights into microbial
growth strategies", PLOS Computational Biology 12 (2016), e1004802,
https://doi.org/10.1371/journal.pcbi.1004802, Methods, "Steady-state analysis of model",
Eq. (21). -/
public theorem selfReplicator_steadyStates (E_M K α : ℝ) (hE_M : 0 < E_M) (hK : 0 < K)
    (hα : α ∈ Ioo 0 1) :
    let F : ℝ → ℝ → ℝ := fun p r => (1 - r) * E_M - (1 + p) * (p / (K + p)) * r
    let G : ℝ → ℝ → ℝ := fun p r => (p / (K + p)) * r * (α - r)
    let μ : ℝ → ℝ → ℝ := fun p r => (p / (K + p)) * r
    let pStar : ℝ := ((1 - α) * E_M - α +
      Real.sqrt (((1 - α) * E_M - α) ^ 2 + 4 * α * (1 - α) * E_M * K)) / (2 * α)
    (F 0 1 = 0 ∧ G 0 1 = 0 ∧ μ 0 1 = 0 ∧ ((0 : ℝ), (1 : ℝ)) ∉ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) ∧
    ((pStar, α) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 ∧ F pStar α = 0 ∧ G pStar α = 0 ∧
      0 < μ pStar α) := by
  intro F G μ pStar
  obtain ⟨hα0, hα1⟩ := hα
  set B := (1 - α) * E_M - α with hB
  set D := B ^ 2 + 4 * α * (1 - α) * E_M * K with hD
  have hC : 0 < 4 * α * (1 - α) * E_M * K := by
    have : 0 < 1 - α := by linarith
    positivity
  have hD0 : 0 ≤ D := by positivity
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have habs : |B| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith)
  have hp : 0 < pStar := by
    change 0 < (B + Real.sqrt D) / (2 * α)
    apply div_pos _ (by linarith)
    linarith [neg_abs_le B]
  -- `pStar` is the positive root of `α p² - B p - (1 - α) E_M K = 0`.
  have hquad : α * pStar ^ 2 - B * pStar - (1 - α) * E_M * K = 0 := by
    change α * ((B + Real.sqrt D) / (2 * α)) ^ 2 - B * ((B + Real.sqrt D) / (2 * α)) -
      (1 - α) * E_M * K = 0
    field_simp
    rw [hD] at hsq
    nlinarith [hsq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [F]
  · simp [G]
  · simp [μ]
  · simp
  · exact ⟨hp, hα0, hα1⟩
  · change (1 - α) * E_M - (1 + pStar) * (pStar / (K + pStar)) * α = 0
    have hKp : K + pStar ≠ 0 := by linarith
    field_simp
    rw [hB] at hquad
    nlinarith [hquad]
  · simp [G]
  · change 0 < pStar / (K + pStar) * α
    have : 0 < K + pStar := by linarith
    positivity

end MathlibExt.Biology.Dynamics.SelfReplicator
