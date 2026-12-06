/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.InnerAutomorphismQuotient

@[expose] public section

namespace MathlibExt.GroupTheory.InnerAutomorphismQuotientWanted

/-- For every group `G`, conjugation has kernel `Subgroup.center G`, and the quotient by
the center is multiplicatively isomorphic to the subgroup of inner automorphisms. The
isomorphism sends the coset of each `g` to `MulAut.conj g`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 3, "Automorphisms of groups",
p. 43, https://www.jmilne.org/math/CourseNotes/GT.pdf.
Formalization: `MathlibExt.GroupTheory.ker_conj_and_quotient_center_equiv_range_conj`. -/
public theorem_wanted ker_conj_and_quotient_center_equiv_range_conj (G : Type*) [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G ∧
      ∃ e : (G ⧸ Subgroup.center G) ≃* (MulAut.conj (G := G)).range,
        ∀ g : G, (e (QuotientGroup.mk g) : MulAut G) = MulAut.conj g

end MathlibExt.GroupTheory.InnerAutomorphismQuotientWanted
