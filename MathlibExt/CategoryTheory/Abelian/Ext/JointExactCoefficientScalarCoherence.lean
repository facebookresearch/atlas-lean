/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientPresentationTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyScalarPresentation

/-!
# Actual scalar coherence of independent-world exact coefficient transports

Native scalar restriction and module ULift have the identity on the original
lifted module vectors. This actual chart gives the source and target scalar
squares of the exact coefficient module and presentation transports. Original
ring actions change, while the exact quotient/cycle readers are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA uB v h

variable {A : Type uA} {B : Type uB} [Ring A] [Ring B]

/-- **Native module scalar restriction and ULift have the actual identity-group chart.**
For `χ:A→B`, original `M:ModuleCat.{v} B`, and lift height `h`,
\(ULift(Res_\chi M)\cong Res_\chi(ULift M)\) is identity on original lifted vectors.

Source: the actual native scalar actions of restriction and module ULift.
-/
def moduleULiftRestrictIso (χ : A →+* B) (M : ModuleCat.{v} B) :
    (ModuleCat.uliftFunctor.{h, v} A).obj ((ModuleCat.restrictScalars χ).obj M) ≅
      (ModuleCat.restrictScalars χ).obj ((ModuleCat.uliftFunctor.{h, v} B).obj M) :=
  LinearEquiv.toModuleIso { AddEquiv.refl _ with map_smul' := fun a z => rfl }

/-- **The actual native scalar/ULift chart is natural on original module maps.**
For original `f:M→N` over `B`, both scalar/ULift paths keep the same original
lifted linear reader on every module vector.

Source: actual native scalar restriction and module ULift map definitions.
-/
theorem moduleULiftRestrictIso_naturality (χ : A →+* B)
    {M N : ModuleCat.{v} B} (f : M ⟶ N) :
    (ModuleCat.uliftFunctor.{h, v} A).map ((ModuleCat.restrictScalars χ).map f) ≫
        (moduleULiftRestrictIso χ N).hom =
      (moduleULiftRestrictIso χ M).hom ≫
        (ModuleCat.restrictScalars χ).map ((ModuleCat.uliftFunctor.{h, v} B).map f) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y) (χ : A →+* B)

/-- **Actual scalar restriction commutes with the independent-world exact coefficient module map.**
For original `F,r,χ,S,m`, the source and target native scalar/ULift charts retain
the same exact quotient reader, with independent source and target Ext carriers.

Source: original coefficient restriction charts and native exact quotient/ULift readers.
-/
theorem jointExactCoefficientMap_scalar (S : CoefficientObstructionDiagram C B) (m : ℕ) :
    jointExactCoefficientMap F r (restrictObject χ S) m ≫
        ((ModuleCat.uliftFunctor.{wC, wD} A).mapIso
            (restrictModuleIso (r.map F) χ (exactCoefficientObject F S) m) ≪≫
          moduleULiftRestrictIso χ
            (coefficientObject (r.map F) (exactCoefficientObject F S) m)).hom =
      ((ModuleCat.uliftFunctor.{wD, wC} A).mapIso (restrictModuleIso r χ S m) ≪≫
          moduleULiftRestrictIso χ (coefficientObject r S m)).hom ≫
        (ModuleCat.restrictScalars χ).map (jointExactCoefficientMap F r S m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  rfl

/-- **Actual scalar restriction commutes with the independent-world exact presentation map.**
For original `F,r,χ,S,m`, the actual cycle/boundary presentation charts and native
scalar/ULift charts give the same original exact quotient reader in both paths.

Source: unchanged original exact cycle/boundary maps and native scalar presentation coordinates.
-/
theorem jointExactCoefficientPresentationMap_scalar
    (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ) :
    jointExactCoefficientPresentationMap F r (S.map (restrictFunctor χ)) m ≫
        ((ModuleCat.uliftFunctor.{wC, wD} A).mapIso (scalarCoefficientPresentationIso
            (r.map F) χ (S.map (exactCoefficientFunctor F)) m) ≪≫
          moduleULiftRestrictIso χ (coefficientPresentationModule
            (r.map F) (S.map (exactCoefficientFunctor F)) m)).hom =
      ((ModuleCat.uliftFunctor.{wD, wC} A).mapIso (scalarCoefficientPresentationIso r χ S m) ≪≫
          moduleULiftRestrictIso χ (coefficientPresentationModule r S m)).hom ≫
        (ModuleCat.restrictScalars χ).map (jointExactCoefficientPresentationMap F r S m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
