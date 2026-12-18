/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientPresentationFunctorLaws
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentationMaps

/-!
# Actual raw exact-functor homology maps and original cycle classes

The published common-universe exact homology map reads up from the original
source and down to the original target. This gives a native linear map across
independent Ext worlds. The proved presentation square identifies its value on
every original cycle class with the class of the actual exact cycle image.
No raw comparison or target class is supplied as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual exact homology comparison gives a raw linear map between original Ext worlds.**
For original `F,S,r,m`, the map \(H(Q_C^m(S))\to H(Q_D^m(FS))\) is the native
ULift up, published actual common-universe comparison, and native down reader.

Source: actual common-universe homology comparison and native ULift module equivalences.
-/
def exactCoefficientHomologyLinearMap :
    (coefficientHomologyFunctor r m).obj S →ₗ[A]
      (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) :=
  ULift.moduleEquiv.toLinearMap.comp
    (((jointNativeExactCoefficientHomologyTransformation F r m).app S).hom.comp
      ULift.moduleEquiv.symm.toLinearMap)

/-- **The raw exact homology map reads down from the actual native lifted comparison.**
For original `F,S,r,m` and homology vector `h`, its value is
\(down(F_H^{ULift}(up(h)))\).

Source: the original native ULift up/down linear readers.
-/
theorem exactCoefficientHomologyLinearMap_apply
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m h =
      (((jointNativeExactCoefficientHomologyTransformation F r m).app S).hom
        (ULift.up h)).down := rfl

/-- **The actual raw exact homology map sends an original cycle class to its exact
cycle-image class.**
For original `F,S,r,m` and `z∈Z_C^m(S)`, \(F_H([z])=[F_Z(z)]\), in the actual
independent source and target Ext-world homology modules.

Source: the proved exact presentation square and original native cycle-class coordinates.
-/
theorem exactCoefficientHomologyLinearMap_class (z : coefficientCycles r S m) :
    exactCoefficientHomologyLinearMap F r S m ((coefficientCycleClass r S m).hom z) =
      (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom
        (exactCoefficientCycleLinearMap F r S m z) := by
  apply (ModuleCat.mono_iff_injective
    (coefficientHomologyPresentationIso (r.map F) (S.map (exactCoefficientFunctor F)) m).hom).mp
    inferInstance
  have hn := congrArg (fun f :
      (ModuleCat.uliftFunctor.{wD, wC} A).obj ((coefficientHomologyFunctor r m).obj S) ⟶
        (ModuleCat.uliftFunctor.{wC, wD} A).obj
          (coefficientPresentationModule (r.map F) (S.map (exactCoefficientFunctor F)) m) =>
      (f.hom (ULift.up ((coefficientCycleClass r S m).hom z))).down)
    (jointNativeExactCoefficientHomology_presentation F r S m)
  change (coefficientHomologyPresentationIso (r.map F)
      (S.map (exactCoefficientFunctor F)) m).hom.hom
      (exactCoefficientHomologyLinearMap F r S m ((coefficientCycleClass r S m).hom z)) =
    exactCoefficientPresentationLinearMap F r S m
      ((coefficientHomologyPresentationIso r S m).hom.hom
        ((coefficientCycleClass r S m).hom z)) at hn
  rw [coefficientCycleClass_coordinate, exactCoefficientPresentationLinearMap_mk] at hn
  rw [coefficientCycleClass_coordinate]
  exact hn

/-- **The raw exact homology map is linear for the original coefficient ring.**
For original `F,S,r,m`, `a:A`, and native source vector `h`,
\(F_H(a h)=aF_H(h)\), with the actual mapped coefficient representation.

Source: the earned raw native exact homology linear map.
-/
theorem exactCoefficientHomologyLinearMap_smul (a : A)
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m (a • h) =
      a • exactCoefficientHomologyLinearMap F r S m h :=
  (exactCoefficientHomologyLinearMap F r S m).map_smul a h

/-- **The actual raw exact homology maps are natural for original coefficient complex maps.**
For original `b:S→T`, exact `F,r,m`, \(F_H H_C(b)=H_D(Fb)F_H\), with no native
homology result supplied as a construction input.

Source: the actual independent-world native homology natural transformation.
-/
theorem exactCoefficientHomologyLinearMap_naturality
    {T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T)
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r T m (((coefficientHomologyFunctor r m).map b).hom h) =
      ((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b)).hom
        (exactCoefficientHomologyLinearMap F r S m h) := by
  exact congrArg (fun f :
      (ModuleCat.uliftFunctor.{wD, wC} A).obj ((coefficientHomologyFunctor r m).obj S) ⟶
        (ModuleCat.uliftFunctor.{wC, wD} A).obj
          ((coefficientHomologyFunctor (r.map F) m).obj
            (T.map (exactCoefficientFunctor F))) => (f.hom (ULift.up h)).down)
    (jointNativeExactCoefficientHomology_naturality F r b m)

/-- **Every raw exact homology map is determined by its original cycle-class images.**
For original `F,S,r,m`, an `A`-linear map agreeing with the actual class formula
on every original cycle representative is the native exact homology map.

Source: earned original cycle-class surjectivity and native linear-map extensionality.
-/
theorem exactCoefficientHomologyLinearMap_unique
    (L : (coefficientHomologyFunctor r m).obj S →ₗ[A]
      (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)))
    (hL : ∀ z : coefficientCycles r S m, L ((coefficientCycleClass r S m).hom z) =
      (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom
        (exactCoefficientCycleLinearMap F r S m z)) :
    L = exactCoefficientHomologyLinearMap F r S m := by
  apply LinearMap.ext
  intro h
  obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r S m h
  exact (hL z).trans (exactCoefficientHomologyLinearMap_class F r S m z).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
