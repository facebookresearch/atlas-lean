/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Characteristic subgroups determined by finite order

An automorphism preserves the order of a finite subgroup, even when the ambient group is
infinite. Thus a finite subgroup that is unique at its order is characteristic.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01 (2025), Remark 3.7(c), p. 46.
-/

public section

namespace MathlibExt.GroupTheory

open Subgroup

/-- **A unique subgroup of a given finite order is characteristic.** If `H` is a finite subgroup
of a group `G` and every finite subgroup of `G` with the same number of elements as `H` equals
`H`, then `H` is characteristic. The ambient group need not be finite.

See J. S. Milne, *Group Theory*, version 4.01 (2025), Remark 3.7(c), p. 46. -/
theorem characteristic_of_unique_card {G : Type*} [Group G] (H : Subgroup G) [Finite H]
    (h : ∀ (K : Subgroup G) [Finite K], Nat.card K = Nat.card H → K = H) : H.Characteristic := by
  refine characteristic_iff_map_eq.mpr fun e ↦ ?_
  let : Finite (H.map e.toMonoidHom) :=
    Finite.of_equiv H (H.equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  exact h _ (card_map_of_injective e.injective)

end MathlibExt.GroupTheory
