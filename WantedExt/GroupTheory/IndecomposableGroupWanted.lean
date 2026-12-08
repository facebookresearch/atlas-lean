/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.IndecomposableGroup

@[expose] public section

namespace MathlibExt.GroupTheory.IndecomposableGroupWanted

open MetaMathlibExt

universe u

/-- **Indecomposable groups.** A group `G` is indecomposable if it is nontrivial and every
isomorphism `G ≃* H × K` has a trivial factor. We use `IsIndecomposableGroup` for this
condition, with no finiteness assumption. Every simple group is indecomposable, but the
converse fails: `S₃` is indecomposable and its alternating subgroup `A₃` is normal,
nontrivial, and proper.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6,
"Krull-Schmidt theorem", p. 98 and Example 6.30(a),
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted indecomposable_group :
    (∀ (G : Type u) [Group G] [IsSimpleGroup G], IsIndecomposableGroup G) ∧
      IsIndecomposableGroup (Equiv.Perm (Fin 3)) ∧
      (alternatingGroup (Fin 3)).Normal ∧
      alternatingGroup (Fin 3) ≠ ⊥ ∧ alternatingGroup (Fin 3) ≠ ⊤

end MathlibExt.GroupTheory.IndecomposableGroupWanted
