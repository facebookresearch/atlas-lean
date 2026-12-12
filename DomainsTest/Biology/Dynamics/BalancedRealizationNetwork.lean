/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.BalancedRealizationNetwork
import Domains.Biology.Dynamics.ComplexBalancedStability

/-! # Stoichiometric-class consequences for the polynomial field of a realization -/

namespace DomainsTest.Biology.Dynamics.BalancedRealizationNetwork

open Domains.Biology.Dynamics BalancedRealizationLP Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped Topology

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
variable {Y : Matrix S V ℕ} {M : Matrix S V ℝ} {K : Matrix V V ℝ} {a : S → ℝ}

-- Uniqueness concerns positive equilibria in one compatibility class, not the whole orthant.
example (hK : Realizes Y M K) (ha : ∀ s, 0 < a s) (hcb : K *ᵥ activity Y a = 0)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ (reactionNetwork Y K).stoichiometricSubspace ∧
      M *ᵥ activity Y x = 0 := by
  simpa only [massActionField_eq_mulVec hK] using
    (reactionNetwork Y K).existsUnique_equilibrium_of_isComplexBalanced
      (fun e => e.2.2) ha (network_complexBalanced hK hcb) hx₀

-- The relative entropy decreases along positive trajectories of the very same M ψ.
example (hK : Realizes Y M K) (ha : ∀ s, 0 < a s) (hcb : K *ᵥ activity Y a = 0)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (M *ᵥ activity Y (x t)) t)
    (hp : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) :
    AntitoneOn (fun t => ReactionNetwork.pseudoHelmholtz a (x t)) (Set.Ici 0) := by
  apply (reactionNetwork Y K).antitoneOn_pseudoHelmholtz (fun e => e.2.2) ha
    (network_complexBalanced hK hcb) _ hp
  simpa only [massActionField_eq_mulVec hK] using hx

-- Both halves of local asymptotic stability refer to the same equilibrium and class.
example (hK : Realizes Y M K) (ha : ∀ s, 0 < a s) (hcb : K *ᵥ activity Y a = 0)
    {b : S → ℝ} (hb : ∀ s, 0 < b s) (heq : M *ᵥ activity Y b = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ → S → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (M *ᵥ activity Y (x t)) t) →
      x 0 - b ∈ (reactionNetwork Y K).stoichiometricSubspace → ‖x 0 - b‖ < δ →
      (∀ t, 0 ≤ t → ‖x t - b‖ < ε) ∧ Filter.Tendsto x Filter.atTop (𝓝 b) := by
  have hc := network_complexBalanced hK hcb
  have he := (massActionField_eq_mulVec hK b).trans heq
  obtain ⟨d, hd, hs⟩ := ComplexBalancedStability.stable _ _ (fun e => e.2.2) a ha hc b hb he ε hε
  obtain ⟨e, he', ht⟩ := ComplexBalancedStability.attractive _ _ (fun r => r.2.2) a ha hc b hb he
  refine ⟨min d e, lt_min hd he', fun x hx hclass hnear => ?_⟩
  simp only [massActionField_eq_mulVec hK] at hs ht
  exact ⟨hs x hx hclass (hnear.trans_le (min_le_left _ _)),
    ht x hx hclass (hnear.trans_le (min_le_right _ _))⟩

end DomainsTest.Biology.Dynamics.BalancedRealizationNetwork
