/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteCyclicSemidirectConjugateImagesWanted

/-- If two actions of a finite cyclic group `Q` on a group `N` have conjugate image subgroups
in `MulAut N`, their semidirect products are isomorphic. Conjugacy means
`α θ(Q) α⁻¹ = θ'(Q)` for some automorphism `α` of `N`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Lemma 3.19 and the notes following
Summary 3.20, p. 50, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted nonempty_mulEquiv_of_conjugate_range
    (N : Type*) (Q : Type*) [Group N] [Group Q] [Finite Q] [IsCyclic Q]
    (θ θ' : Q →* MulAut N)
    (hconj : ∃ α : MulAut N, θ.range.map (MulAut.conj α).toMonoidHom = θ'.range) :
    Nonempty ((N ⋊[θ] Q) ≃* (N ⋊[θ'] Q))

end MathlibExt.GroupTheory.FiniteCyclicSemidirectConjugateImagesWanted
