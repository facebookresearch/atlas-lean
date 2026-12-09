/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.InnerAutomorphismQuotient

public section

namespace MathlibExt.GroupTheory.CompleteGroupWanted

/-- **Complete group.** For a group `G`, completeness is the proposition that there exists
`e : G ≃* MulAut G` with `e g = MulAut.conj g` for every `g : G`. Thus the conjugation
homomorphism, sending `g` to the automorphism `h ↦ g * h * g⁻¹`, is an isomorphism.

Completeness is also equivalent to `Subgroup.center G = ⊥` together with every
`α : MulAut G` equalling `MulAut.conj g` for some `g : G`, since the kernel of
`MulAut.conj` is the center.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Definition 3.3 and the
sentence following it, p. 44, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
def_wanted complete_group (G : Type*) [Group G] :
    { complete : Prop //
        (complete ↔ ∃ e : G ≃* MulAut G, ∀ g : G, e g = MulAut.conj g) ∧
        (complete ↔ Subgroup.center G = ⊥ ∧
          ∀ α : MulAut G, ∃ g : G, MulAut.conj g = α) }

end MathlibExt.GroupTheory.CompleteGroupWanted
