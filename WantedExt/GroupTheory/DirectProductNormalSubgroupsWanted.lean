/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Basic

namespace MathlibExt.GroupTheory.DirectProductNormalSubgroupsWanted

/-- The multiplication map `H₁ × H₂ → G`, `(h₁, h₂) ↦ h₁ * h₂`, is a group isomorphism if and
only if every element of `G` is a product of an element of `H₁` and an element of `H₂`,
`H₁ ⊓ H₂ = ⊥`, and both subgroups are normal in `G`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 1, Propositions 1.50 and 1.51,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>. -/
public theorem_wanted multiplication_isomorphism_iff
    (G : Type*) [Group G] (H₁ H₂ : Subgroup G) :
    (∃ e : H₁ × H₂ ≃* G,
      ∀ (h₁ : H₁) (h₂ : H₂), e (h₁, h₂) = (h₁ : G) * (h₂ : G)) ↔
    (∀ g : G, ∃ (h₁ : H₁) (h₂ : H₂), g = (h₁ : G) * (h₂ : G)) ∧
      H₁ ⊓ H₂ = ⊥ ∧ H₁.Normal ∧ H₂.Normal

end MathlibExt.GroupTheory.DirectProductNormalSubgroupsWanted
