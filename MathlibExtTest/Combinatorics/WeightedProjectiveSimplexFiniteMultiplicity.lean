/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexFiniteMultiplicity

/-! # Regression tests for finiteness of IDP reflexive multiplicities -/

open MetaMathlibExt

private def support : Fin 2 → ℕ := ![2, 3]

private theorem support_pos : ∀ i, 1 ≤ support i := by decide

private theorem support_strictMono : StrictMono support := by
  simp only [StrictMono, Fin.forall_fin_two]
  decide

-- Independently of the general finiteness theorem, the two-weight classification forces
-- both multiplicities to be one. This gives a finite superset containing just one vector.
example : {x : Fin 2 → ℕ | (∀ i, 1 ≤ x i) ∧
    IsReflexive (weightedSimplexList (expandSupport support x)) ∧
    HasIDP (weightedSimplexList (expandSupport support x))}.Finite := by
  refine (Set.finite_singleton (![1, 1] : Fin 2 → ℕ)).subset ?_
  rintro x ⟨hxpos, href, hidp⟩
  have hv := ValidSupport.of_injective (by decide : 0 < 2) support_strictMono.injective
    support_pos hxpos
  have hnec := idp_reflexive_implies_support_necessary support x hv href hidp
  rcases (two_supported_classification support x support_pos hxpos support_strictMono).1 hnec with
    ⟨h, -⟩ | ⟨h₁, h₂⟩
  · exact ((by decide : (2 : ℕ) ≠ 1) h).elim
  · change 2 = 1 + x 1 at h₁
    change 3 = 1 + (1 + x 1) * x 0 at h₂
    have hx₁ : x 1 = 1 := by omega
    rw [hx₁] at h₂
    have hx₀ : x 0 = 1 := by omega
    exact Set.mem_singleton_iff.mpr (funext (Fin.forall_fin_two.mpr ⟨hx₀, hx₁⟩))

-- The candidate is indeed a solution of the necessary condition at both moduli.
example : SatisfiesSupportIDPNecessary support ![1, 1] :=
  (two_supported_classification support ![1, 1] support_pos (by decide) support_strictMono).2
    (Or.inr ⟨by decide, by decide⟩)

-- A client of the public theorem, using the witness that 2 does not divide 3.
example : {x : Fin 2 → ℕ | (∀ i, 1 ≤ x i) ∧
    IsReflexive (weightedSimplexList (expandSupport support x)) ∧
    HasIDP (weightedSimplexList (expandSupport support x))}.Finite :=
  finite_idp_reflexive_multiplicities support support_pos support_strictMono
    ⟨0, by decide, by decide⟩
