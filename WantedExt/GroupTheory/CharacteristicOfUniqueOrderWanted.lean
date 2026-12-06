/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace MathlibExt.GroupTheory.CharacteristicOfUniqueOrderWanted

/-- A finite subgroup `H` of a group `G` with `m` elements is characteristic if every finite
subgroup of `G` with `m` elements equals `H`. The ambient group need not be finite.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Remark 3.7(c), p. 46,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted characteristic_of_unique_card {G : Type*} [Group G]
    (H : Subgroup G) [Finite H] {m : ℕ} (hcard : Nat.card H = m)
    (hunique : ∀ (K : Subgroup G) [Finite K], Nat.card K = m → K = H) :
    H.Characteristic

end MathlibExt.GroupTheory.CharacteristicOfUniqueOrderWanted
