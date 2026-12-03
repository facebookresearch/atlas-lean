/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

/-!
# Additivity of finite correspondences

The hom groups are the existing groups of integral finite-transfer cycles. The two additivity laws
for the fixed composition then make the category preadditive, without choosing new hom operations.
-/

@[expose] public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

/-- The additive structure is required to use exactly the integral coefficient operations.
Given the laws for the fixed composition and graph cycles, the finite-correspondence category is
preadditive with its existing hom groups. In particular, zero, addition and negation act on every
integral coefficient as zero, addition and negation in `ℤ`. Use this construction as a local
`CorrespondenceAdditivity` instance when the chosen composition and graph data are in scope. -/
@[instance_reducible]
def finite_correspondence_additivity (k : Type) [Field k]
    (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G] :
    CorrespondenceAdditivity D G where
  preadditive :=
    { homGroup := fun U X => (inferInstance : AddCommGroup (Cycles U.scheme X.scheme))
      add_comp := fun U X Y a a' b =>
        CorrespondenceLaws.add_left (D := D) (G := G) U.scheme X.scheme Y.scheme a a' b
      comp_add := fun U X Y a b b' =>
        CorrespondenceLaws.add_right (D := D) (G := G) U.scheme X.scheme Y.scheme a b b' }
  zero_coeff := by
    intro U X z
    exact Finsupp.zero_apply
  add_coeff := by
    intro U X a b z
    exact Finsupp.add_apply _ _ _
  neg_coeff := by
    intro U X a z
    exact Finsupp.neg_apply _ _
