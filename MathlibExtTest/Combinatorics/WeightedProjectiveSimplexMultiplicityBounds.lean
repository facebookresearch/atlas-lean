/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexMultiplicityBounds

/-! # Regression tests for multiplicity bounds of IDP reflexive weighted simplices -/

open MetaMathlibExt

private def support : Fin 2 → ℕ := ![3, 4]

private theorem support_pos : ∀ i, 1 ≤ support i := by decide

private theorem support_strictMono : StrictMono support := by
  simp only [StrictMono, Fin.forall_fin_two]
  decide

-- Independently compute both bounds. The remainder identities read `1 + 3 * x₀ = 4`
-- and `1 + x₁ = 3`, so the multiplicities are 1 and 2, against bounds 1 and 3.
example (x : Fin 2 → ℕ) (h : SatisfiesSupportIDPNecessary support x) :
    x 0 ≤ support 1 / support 0 ∧ x 1 ≤ support 0 / (support 1 % support 0) := by
  have h₀ := h.sum_mod_eq 1
  have h₁ := h.sum_mod_eq 0
  rw [Fin.sum_univ_two] at h₀ h₁
  change 1 + (x 0 * 3 + x 1 * 0) = 4 at h₀
  change 1 + (x 0 * 0 + x 1 * 1) = 3 at h₁
  change x 0 ≤ 1 ∧ x 1 ≤ 3
  constructor <;> omega

-- A client obtains both bounds from the geometric hypotheses; 3 does not divide 4.
example (x : Fin 2 → ℕ) (hx : ∀ i, 1 ≤ x i)
    (href : IsReflexive (weightedSimplexList (expandSupport support x)))
    (hidp : HasIDP (weightedSimplexList (expandSupport support x))) : x 0 ≤ 1 ∧ x 1 ≤ 3 := by
  obtain ⟨hnext, hlast⟩ :=
    idp_reflexive_multiplicity_bounds support x support_pos hx support_strictMono href hidp
  have h₀ := hnext (0 : Fin 2) (by decide)
  have h₁ := hlast (0 : Fin 2) (by decide) (by decide)
  change x 0 ≤ 1 at h₀
  change x 1 ≤ 3 at h₁
  exact ⟨h₀, h₁⟩
