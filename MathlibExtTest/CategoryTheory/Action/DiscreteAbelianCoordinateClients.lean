/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Action.DiscreteAbelian

/-!
# Nonzero additive coordinates of discrete action morphisms

The equivariant map doubling an integer sends three to six after it is bundled as
a morphism of discrete actions, after forgetting the action, and after restriction
along the identity continuous character. These values use the same independently
defined additive map on the ordinary discrete integer group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace DiscreteAbelianCoordinateClients

private instance : TopologicalSpace PUnit := ⊥
private instance : DiscreteTopology PUnit := ⟨rfl⟩
private instance : TopologicalSpace ℤ := ⊥
private instance : DiscreteTopology ℤ := ⟨rfl⟩
private instance : DistribMulAction PUnit ℤ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
private instance : ContinuousSMul PUnit ℤ := ⟨continuous_of_discreteTopology⟩

private abbrev X := DiscreteAbelianAction.of PUnit ℤ
private def twice : ℤ →+ ℤ := 2 • AddMonoidHom.id ℤ
private def f : X ⟶ X := DiscreteAbelianAction.ofAddHom
  { __ := twice, map_smul' := fun _ _ => rfl }

example : DiscreteAbelianAction.homToAdd f (3 : ℤ) = (6 : ℤ) := by
  rfl

example : ((DiscreteAbelianAction.forget PUnit).map f).hom (3 : ℤ) = (6 : ℤ) := by
  rfl

example :
    DiscreteAbelianAction.homToAdd
      ((DiscreteAbelianAction.res (ContinuousMonoidHom.id PUnit)).map f)
      (3 : ℤ) = (6 : ℤ) := by
  rfl

end DiscreteAbelianCoordinateClients
