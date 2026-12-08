/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

/-! Tests for `MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality`. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality (pushforward)

namespace EtaleCohomologyFunctorialityTest

#check @pullbackAdjunction
#check @constantSheafPullbackIso
#check @cohomologyPullback
#check @constantCohomologyPullback

-- Inverse image along a morphism of schemes is exact.
example {Y X : Scheme.{0}} (g : Y ⟶ X) : Limits.PreservesFiniteLimits (pullback g) :=
  inferInstance
example {Y X : Scheme.{0}} (g : Y ⟶ X) : Limits.PreservesFiniteColimits (pullback g) :=
  inferInstance

-- Inverse image of a short exact sequence of étale sheaves is short exact.
example {Y X : Scheme.{0}} (g : Y ⟶ X) (S : ShortComplex (Coefficients X)) (hS : S.ShortExact) :
    (S.map (pullback g)).ShortExact :=
  hS.map_of_exact (pullback g)

-- The inverse image of the constant sheaf `ℤ` is the constant sheaf `ℤ`.
noncomputable example {Y X : Scheme.{0}} (g : Y ⟶ X) :
    (pullback g).obj (constantUnit X) ≅ constantUnit Y :=
  constantUnitPullbackIso g

-- Inverse image along an isomorphism `α` is direct image along `α⁻¹`.
noncomputable example {Y X : Scheme.{0}} (α : Y ≅ X) : pullback α.hom ≅ pushforward α.inv :=
  pullbackIsoPushforwardInv α

-- Pulling back along a composite of coefficient maps, in degree 1.
example {Y X : Scheme.{0}} [HasExt.{2} (Coefficients X)] [HasExt.{2} (Coefficients Y)]
    (g : Y ⟶ X) {F F' : Coefficients X} {G G' : Coefficients Y} (f : F' ⟶ F)
    (c : (pullback g).obj F ⟶ G) (d : G ⟶ G') (x : Abelian.Ext.{2} (constantUnit X) F' 1) :
    cohomologyPullback g (c ≫ d) 1 (x.comp (Abelian.Ext.mk₀ f) (add_zero 1)) =
      (cohomologyPullback g ((pullback g).map f ≫ c) 1 x).comp (Abelian.Ext.mk₀ d) (add_zero 1) := by
  rw [cohomologyPullback_comp_mk₀, ← Category.assoc, cohomologyPullback_comp]

-- The constant-coefficient pullback with the coefficient `ℤ`, in degree zero, sends the identity
-- class to the identity class.
example {Y X : Scheme.{0}} [HasExt.{2} (Coefficients X)] [HasExt.{2} (Coefficients Y)]
    (g : Y ⟶ X) :
    constantCohomologyPullback g (ModuleCat.of Scalar Scalar) 0
        (Abelian.Ext.mk₀ (𝟙 (constantUnit X))) =
      Abelian.Ext.mk₀ (𝟙 (constantUnit Y)) := by
  rw [constantCohomologyPullback_eq, cohomologyPullback_apply, constantUnitPullbackIso_inv]
  change (Abelian.Ext.mk₀ ((constantSheafPullbackIso g).inv.app (ModuleCat.of Scalar Scalar))).comp
      ((Abelian.Ext.mapExactFunctor (pullback g) (Abelian.Ext.mk₀
        (𝟙 ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj
          (ModuleCat.of Scalar Scalar))))).comp
        (Abelian.Ext.mk₀ ((constantSheafPullbackIso g).hom.app (ModuleCat.of Scalar Scalar)))
        (add_zero 0)) (zero_add 0) =
    Abelian.Ext.mk₀ (𝟙 ((constantSheaf Y.smallEtaleTopology (ModuleCat.{1} Scalar)).obj
      (ModuleCat.of Scalar Scalar)))
  rw [Abelian.Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, Abelian.Ext.mk₀_id_comp,
    Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app]

end EtaleCohomologyFunctorialityTest
