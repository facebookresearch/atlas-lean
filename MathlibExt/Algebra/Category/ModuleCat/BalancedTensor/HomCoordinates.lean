/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Bifunctor
public import MathlibExt.Algebra.Homology.ChainComplex.ModuleHomCochainComplex
public meta import Mathlib.Tactic.DSimpPercent

/-!
# Precomposition in additive Hom groups

For a ring `R`, a left `R`-module `N` and an additive group `I`, additive maps `N → I` carry
the right `R`-action `(h r)(n) = h(r n)`. Precomposition with an `R`-linear map is right
`R`-linear for this action. The ring universe is independent of the common carrier universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulOpposite

namespace ModuleCat.BalancedTensor

universe u v

variable (R : Type u) [Ring R]

/-- Right-linear precomposition on additive Hom groups.

For an `R`-linear morphism `f : N' ⟶ N`, precomposition gives an `Rᵐᵒᵖ`-linear map `Hom_ℤ(N,
I) → Hom_ℤ(N', I)` using their domain-action module structures. -/
def homGroupPrecomp {N N' : ModuleCat.{v} R} (f : N' ⟶ N) (I : AddCommGrpCat.{v}) :
    letI := ChainComplex.homGroupModule R N I
    letI := ChainComplex.homGroupModule R N' I
    ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I) →ₗ[Rᵐᵒᵖ]
      ((forget₂ (ModuleCat R) AddCommGrpCat).obj N' ⟶ I) := by
  letI := ChainComplex.homGroupModule R N I
  letI := ChainComplex.homGroupModule R N' I
  refine
    { toFun := fun g => (forget₂ (ModuleCat R) AddCommGrpCat).map f ≫ g
      map_add' := by
        intro g h
        exact Preadditive.comp_add
          ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj N')
          ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj N) I
          ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map f) g h
      map_smul' := ?_ }
  intro r g
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change (r • g).hom (f.hom x) =
    (r • ((forget₂ (ModuleCat R) AddCommGrpCat).map f ≫ g)).hom x
  have hLeft := ChainComplex.homGroupModule_smul_apply R N I r g
    (show N from f.hom x)
  have hRight := ChainComplex.homGroupModule_smul_apply R N' I r
    ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map f ≫ g) (show N' from x)
  have hLinear := congrArg g.hom (f.hom.map_smul r.unop (show N' from x)).symm
  exact hLeft.trans (hLinear.trans hRight.symm)

/-- Evaluation formula for additive Hom precomposition.

For `g : N → I` and `x : N'`, the precomposed map satisfies `(homGroupPrecomp R f I g)(x) =
g(f x)`. -/
@[simp]
theorem homGroupPrecomp_apply {N N' : ModuleCat.{v} R} (f : N' ⟶ N)
    (I : AddCommGrpCat.{v}) (g : (forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I) (x : N') :
    dsimp% only [ModuleCat.forget₂_obj] (
    letI := ChainComplex.homGroupModule R N I
    letI := ChainComplex.homGroupModule R N' I
    (@AddCommGrpCat.Hom.hom (AddCommGrpCat.of N') I (homGroupPrecomp R f I g)) x =
      g.hom (f.hom x)) := rfl

end ModuleCat.BalancedTensor
