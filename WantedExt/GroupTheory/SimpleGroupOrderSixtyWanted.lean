/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Simple groups of order 60
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleGroupOrderSixtyWanted

/-- Every simple group of order 60 is isomorphic to the alternating group `A₅`, the group of
even permutations of five elements. The order hypothesis already implies finiteness.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Example 5.19, pp. 84–85,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted simpleGroupOrderSixtyIsAlternating (G : Type*) [Group G]
    [IsSimpleGroup G] (hcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5))

end MathlibExt.GroupTheory.SimpleGroupOrderSixtyWanted
