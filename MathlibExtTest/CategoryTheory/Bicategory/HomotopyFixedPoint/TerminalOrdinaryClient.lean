/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalTransformation

/-!
# Terminal normalization and point lifts

The section retains ambient cells, and normalization of an arbitrary terminal-source
pseudofunctor retains both naturality squares and both chosen modification caps.
-/

noncomputable section

open CategoryTheory Category Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.IdentityLoop.TerminalComponent

universe wT vT uT wB vB uB

variable {B : Type uB} [Bicategory.{wB, vB} B]
  (ψ φ : Functors.{wT, vT, uT, wB, vB, uB} B)

example {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    (constantSection.{wT, vT, uT} (B := B)).map₂ η = constantModification.{wT, vT, uT} η :=
  constantSection_map₂ η

example (x : B) :
    (constantSection.{wT, vT, uT} (B := B)).mapId x = constantIdentityIso.{wT, vT, uT} x :=
  constantSection_mapId x

example {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    (constantSection.{wT, vT, uT} (B := B)).mapComp f g =
      constantCompositionIso.{wT, vT, uT} f g := constantSection_mapComp f g

example :
    ψ.mapComp sourceIdentity.{wT, vT, uT} sourceIdentity.{wT, vT, uT} =
      (λ_ (ψ.map sourceIdentity.{wT, vT, uT})).symm ≪≫
        whiskerRightIso (ψ.mapId sourcePoint).symm (ψ.map sourceIdentity.{wT, vT, uT}) :=
  originalMapComp ψ

example : (toConstant ψ).naturality sourceIdentity.{wT, vT, uT} = forwardNaturality ψ :=
  toConstant_naturality ψ

example : (fromConstant ψ).naturality sourceIdentity.{wT, vT, uT} = reverseNaturality ψ :=
  fromConstant_naturality ψ

example : (normalizationEquivalence ψ).hom = toConstant ψ := normalizationEquivalence_hom ψ

example : (normalizationEquivalence ψ).inv = fromConstant ψ := normalizationEquivalence_inv ψ

example : (normalizationEquivalence ψ).unit = normalizationUnit ψ := normalizationEquivalence_unit ψ

example : (normalizationEquivalence ψ).counit = normalizationCounit ψ :=
  normalizationEquivalence_counit ψ

example : (normalizationUnit ψ).hom.as.app sourcePoint = (ρ_ (𝟙 (ψ.obj sourcePoint))).inv :=
  normalizationUnit_hom_app ψ

example : (normalizationCounit ψ).hom.as.app sourcePoint = (ρ_ (𝟙 (ψ.obj sourcePoint))).hom :=
  normalizationCounit_hom_app ψ

example : leftZigzag (normalizationUnit ψ).hom (normalizationCounit ψ).hom =
    (λ_ (toConstant ψ)).hom ≫ (ρ_ (toConstant ψ)).inv := normalizationEquivalence_left_triangle ψ

example : rightZigzag (normalizationUnit ψ).hom (normalizationCounit ψ).hom =
    (ρ_ (fromConstant ψ)).hom ≫ (λ_ (fromConstant ψ)).inv :=
  normalizationEquivalence_right_triangle ψ

example (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) : ψ ⟶ φ :=
  pointTransformation ψ φ f

example (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    (pointTransformation ψ φ f).app sourcePoint.{uT} = f := pointTransformation_app ψ φ f

example (f : ψ.obj sourcePoint.{uT} ⟶ φ.obj sourcePoint.{uT}) :
    (pointTransformation ψ φ f).naturality sourceIdentity.{wT, vT, uT} =
      whiskerRightIso (ψ.mapId sourcePoint.{uT}) f ≪≫ λ_ f ≪≫
        (ρ_ f).symm ≪≫ whiskerLeftIso f (φ.mapId sourcePoint.{uT}).symm :=
  pointTransformation_naturality ψ φ f

end CategoryTheory.Bicategory.IdentityLoop.TerminalComponent
