/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

universe u

namespace MathlibExt.GroupTheory.HolomorphWanted

/-- The holomorph of a group `G` is the group `G ⋊ Aut(G)` in which an automorphism
`α` acts on `g : G` by `α g`. It is specified as a bundled group equal to the
semidirect product with action `MonoidHom.id (MulAut G)`.

Source: Peter J. Cameron, *Notes on finite group theory* (October 2013),
§3.1.2, opening definition, p. 70,
https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf. -/
def_wanted holomorph (G : Type u) [Group G] :
    { H : GrpCat.{u} //
      H = GrpCat.of (SemidirectProduct G (MulAut G) (MonoidHom.id (MulAut G))) }

end MathlibExt.GroupTheory.HolomorphWanted
