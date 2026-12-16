/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Conjugates of a subgroup and cosets of its normalizer

The conjugates of a subgroup are the orbit of the subgroup under conjugation. Its stabilizer is
its normalizer, so a left coset of the normalizer determines exactly one conjugate subgroup.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01,
  Example 4.6 and Corollary 4.8, pp. 60–61.
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

/-- The set of conjugates `g H g⁻¹` of a subgroup `H` in `G`. -/
def conjugateSubgroups (H : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G ↦ ConjAct.toConjAct g • H

/-- Left cosets of the normalizer of `H` are in bijection with its conjugate subgroups. -/
noncomputable def normalizerCosetsEquivConjugates (H : Subgroup G) :
    (G ⧸ normalizer (H : Set G)) ≃ H.conjugateSubgroups := by
  letI : MulAction G (Subgroup G) :=
    MulAction.compHom (Subgroup G) (ConjAct.toConjAct (G := G)).toMonoidHom
  have h : normalizer (H : Set G) = MulAction.stabilizer G H := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    exact conjAct_pointwise_smul_iff.symm
  exact (quotientEquivOfEq h).trans (MulAction.orbitEquivQuotientStabilizer G H).symm

/-- The coset represented by `g` is sent to the conjugate `g H g⁻¹`. -/
@[simp] theorem normalizerCosetsEquivConjugates_mk (H : Subgroup G) (g : G) :
    (H.normalizerCosetsEquivConjugates (QuotientGroup.mk g) : Subgroup G) =
      ConjAct.toConjAct g • H := by
  rfl

/-- The number of conjugate subgroups is the index of the normalizer. With `Nat.card`, both
values are zero when the coset space is infinite. -/
theorem card_conjugateSubgroups (H : Subgroup G) :
    Nat.card H.conjugateSubgroups = (normalizer (H : Set G)).index :=
  Nat.card_congr H.normalizerCosetsEquivConjugates.symm

/-- The number of conjugates of a subgroup divides the order of the group. With `Nat.card`, the
order of an infinite group is zero, so the statement is trivial for infinite groups. -/
theorem card_conjugateSubgroups_dvd_card (H : Subgroup G) :
    Nat.card H.conjugateSubgroups ∣ Nat.card G := by
  rw [card_conjugateSubgroups]
  exact (normalizer (H : Set G)).index_dvd_card

end Subgroup
