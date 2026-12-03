/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Admissible subgroups of a group with operators

A group of operators `A` acts on `G` by group automorphisms, represented by
`MulDistribMulAction A G`. An admissible subgroup is one whose membership is preserved
and reflected by every operator. Equivalently, it is closed under the action, or its
pointwise image under every operator is itself. For conjugation this is normality, and
for the action of all automorphisms it is characteristicity.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01
  (2025), Chapter 6, “Groups with operators,” pp. 96–97, including Example 6.25.
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G]

section Operators

variable (A : Type*) [Group A] [MulDistribMulAction A G] (H : Subgroup G)

/-- A subgroup `H` is admissible for the action of `A` if `x ∈ H` exactly when `a • x ∈ H`
for every operator `a : A` and element `x : G`. -/
def IsAdmissible : Prop :=
  ∀ (a : A) (x : G), x ∈ H ↔ a • x ∈ H

/-- A subgroup is admissible exactly when it is closed under the action. -/
theorem isAdmissible_iff_smul_mem :
    H.IsAdmissible A ↔ ∀ (a : A) (x : G), x ∈ H → a • x ∈ H := by
  constructor
  · intro h a x hx
    exact (h a x).mp hx
  · intro h a x
    refine ⟨h a x, ?_⟩
    intro hx
    simpa only [smul_smul, inv_mul_cancel, one_smul] using h a⁻¹ (a • x) hx

/-- A subgroup is admissible exactly when its pointwise image under each operator equals itself. -/
theorem isAdmissible_iff_pointwise_smul_eq :
    H.IsAdmissible A ↔ ∀ a : A, a • H = H := by
  constructor
  · intro h a
    apply SetLike.ext
    intro x
    exact mem_pointwise_smul_iff_inv_smul_mem.trans (h a⁻¹ x).symm
  · intro h a x
    simpa only [h a] using (smul_mem_pointwise_smul_iff (a := a) (S := H) (x := x)).symm

end Operators

/-- The admissible subgroups for the conjugation action are the normal subgroups. -/
theorem isAdmissible_conjAct_iff_normal (H : Subgroup G) :
    H.IsAdmissible (ConjAct G) ↔ H.Normal := by
  constructor
  · intro h
    refine ⟨fun x hx g => ?_⟩
    simpa only [ConjAct.toConjAct_smul] using (h (ConjAct.toConjAct g) x).mp hx
  · intro h
    exact (isAdmissible_iff_pointwise_smul_eq (ConjAct G) H).mpr h.conjAct

/-- The admissible subgroups for the action of all automorphisms are the
characteristic subgroups. -/
theorem isAdmissible_mulAut_iff_characteristic (H : Subgroup G) :
    H.IsAdmissible (MulAut G) ↔ H.Characteristic := by
  refine (isAdmissible_iff_smul_mem (MulAut G) H).trans ?_
  constructor
  · intro h
    apply characteristic_iff_le_comap.mpr
    intro e x hx
    change e x ∈ H
    simpa only [MulAut.smul_def] using h e x hx
  · intro h e x hx
    rw [MulAut.smul_def]
    exact characteristic_iff_le_comap.mp h e hx

end Subgroup
