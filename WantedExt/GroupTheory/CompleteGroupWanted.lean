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

/-- **Complete group.** A group $G$ is complete precisely when the conjugation homomorphism
$G \to \operatorname{Aut}(G)$ is an isomorphism. This homomorphism sends each $g \in G$ to the
automorphism $h \mapsto ghg^{-1}$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Definition 3.3, p. 44,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
def_wanted complete_group (G : Type*) [Group G] :
    { complete : Prop // complete ↔ ∃ e : G ≃* MulAut G, ∀ g : G, e g = MulAut.conj g }

end MathlibExt.GroupTheory.CompleteGroupWanted
