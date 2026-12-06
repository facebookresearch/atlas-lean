/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace MathlibExt.GroupTheory.NilpotencyClassIteratedCommutatorsWanted

open scoped commutatorElement

/-- The left-normed commutator of `m + 1` elements, with `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`.
For `m = 0`, this is the single element itself. -/
def leftNormedCommutator {G : Type*} [Group G] : (m : ℕ) → (Fin (m + 1) → G) → G
  | 0, g => g 0
  | m + 1, g => ⁅leftNormedCommutator m (fun i => g i.castSucc), g (Fin.last (m + 1))⁆

/-- A group `G` is nilpotent of class at most `m`, meaning its `m`th upper central series term
is all of `G`, if and only if every left-normed commutator of `m + 1` elements is `1`.
The case `m = 0` says that `G` is trivial, and `m = 1` says that `G` is abelian.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 6.15, p. 94,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>. -/
public theorem_wanted upperCentralSeries_eq_top_iff_leftNormedCommutator_eq_one
    (G : Type*) [Group G] (m : ℕ) :
    Subgroup.upperCentralSeries G m = ⊤ ↔
      ∀ g : Fin (m + 1) → G, leftNormedCommutator m g = 1

end MathlibExt.GroupTheory.NilpotencyClassIteratedCommutatorsWanted
