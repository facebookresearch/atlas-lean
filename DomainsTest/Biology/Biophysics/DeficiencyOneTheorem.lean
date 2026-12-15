/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.DeficiencyOneTheorem

/-!
# At most one positive steady state per compatibility class

`DomainsTest.Biology.Biophysics.DeficiencyOneTheorem.subsingleton_pos_steadyState` restates the
uniqueness half of the deficiency-one theorem as: the positive steady states in the positive
stoichiometric compatibility class of `x₀` form a subsingleton.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.DeficiencyOneTheorem

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

private theorem subsingleton_pos_steadyState {S ρ : Type*} (N : ReactionNetwork S ρ)
    [Fintype S] [Fintype ρ] (hT : OneTerminalClassPerLinkageClass N)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (x₀ : S → ℝ) :
    {x : S → ℝ | (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k x = 0}.Subsingleton := by
  rintro x ⟨hx, hx₀, hxe⟩ y ⟨hy, hy₀, hye⟩
  refine eq_of_pos_steadyState N hT hδ hsum hk hx hy ?_ hxe hye
  have : x - y = (x - x₀) - (y - x₀) := by abel
  rw [this]
  exact N.stoichiometricSubspace.sub_mem hx₀ hy₀

end DomainsTest.Biology.Biophysics.DeficiencyOneTheorem
