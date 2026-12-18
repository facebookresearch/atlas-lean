/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactCoefficientHomologyTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentation
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual exact-functor cycle and presentation transport across independent worlds

The original exact coefficient map preserves the actual cycle predicate by its
original second-map square. Its original first-map square proves boundary
containment before the native quotient map is constructed. Native ULift then
gives the common-universe presentation map. Native mapped left-homology data
binds it to the actual independent-world homology comparison.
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

/-- **Actual exact coefficient transport preserves the original cycle predicate.**
For original `F,S,r,m`, the linear map
\(Z_C^m(S)\to Z_D^m(FS)\) is the exact middle quotient map corestricted by the
proved actual second-map naturality square, in independent Ext worlds.

Source: actual exact coefficient linear transport and its original complex-map square.
-/
def exactCoefficientCycleLinearMap : coefficientCycles r S m →ₗ[A]
    coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m :=
  LinearMap.codRestrict _
    ((exactCoefficientLinearMap F r S.X₂ m).comp (coefficientCycles r S m).subtype)
    (fun z => by
      change (coefficientMap (r.map F) (exactCoefficientMap F S.g) m).hom
          (exactCoefficientLinearMap F r S.X₂ m z.val) = 0
      rw [← exactCoefficientLinearMap_naturality, z.property, map_zero])

/-- **The actual exact cycle map retains the original middle vector.**
For original `F,S,r,m` and cycle `z`, its target middle vector is the native exact
quotient image of `z.val`.

Source: the actual native cycle corestriction of the exact coefficient linear map.
-/
theorem exactCoefficientCycleLinearMap_val (z : coefficientCycles r S m) :
    (exactCoefficientCycleLinearMap F r S m z).val =
      exactCoefficientLinearMap F r S.X₂ m z.val := rfl

/-- **The original first square transports the actual boundary corestriction.**
For original `F,S,r,m,x`, \(F_Z Q_C(S.f)(x)=Q_D(FS.f)F_Q(x)\), with both first maps
corestricted to the actual native cycle modules.

Source: the proved original exact coefficient naturality at the first complex map.
-/
theorem exactCoefficientCycleLinearMap_toCycles (x : coefficientObject r S.X₁ m) :
    exactCoefficientCycleLinearMap F r S m (coefficientToCycles r S m x) =
      coefficientToCycles (r.map F) (S.map (exactCoefficientFunctor F)) m
        (exactCoefficientLinearMap F r S.X₁ m x) := by
  apply Subtype.ext
  exact exactCoefficientLinearMap_naturality F r S.f m x

/-- **The actual exact cycle map preserves original boundary membership.**
For original `F,S,r,m` and `z∈B_C^m(S)`, its actual cycle image belongs to
\(B_D^m(FS)\), with an explicit original first-object image witness.

Source: the earned actual first-map corestriction square.
-/
theorem exactCoefficientCycleLinearMap_boundary (z : coefficientCycles r S m)
    (hz : z ∈ coefficientBoundaries r S m) :
    exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨exactCoefficientLinearMap F r S.X₁ m x,
    (exactCoefficientCycleLinearMap_toCycles F r S m x).symm⟩

/-- **Actual exact cycle transport descends to the original native homology presentation quotient.**
For original `F,S,r,m`, \(P_C^m(S)\to P_D^m(FS)\) is native `Submodule.mapQ` on
the actual cycle map, using the proved boundary containment.

Source: actual original cycle/boundary transport and native quotient mapping.
-/
def exactCoefficientPresentationLinearMap : coefficientPresentationModule r S m →ₗ[A]
    coefficientPresentationModule (r.map F) (S.map (exactCoefficientFunctor F)) m :=
  (coefficientBoundaries r S m).mapQ
    (coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (exactCoefficientCycleLinearMap F r S m)
    (fun z hz => exactCoefficientCycleLinearMap_boundary F r S m z hz)

/-- **The actual exact presentation map retains each original quotient representative.**
For original `F,S,r,m` and cycle `z`, \(F_P([z])=[F_Z(z)]\).

Source: the native actual quotient-map representative equation.
-/
theorem exactCoefficientPresentationLinearMap_mk (z : coefficientCycles r S m) :
    exactCoefficientPresentationLinearMap F r S m (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (exactCoefficientCycleLinearMap F r S m z) := rfl

/-- **Native ULift gives the actual common-universe exact cycle module map.**
For original `F,S,r,m`, this is the original cycle linear map between native lifted
cycle modules, with carrier universe `max wC wD`.

Source: actual exact cycle transport and native module ULift linear equivalences.
-/
def jointExactCoefficientCycleMap :
    (ModuleCat.uliftFunctor.{wD, wC} A).obj (ModuleCat.of A (coefficientCycles r S m)) ⟶
      (ModuleCat.uliftFunctor.{wC, wD} A).obj (ModuleCat.of A
        (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((exactCoefficientCycleLinearMap F r S m).comp ULift.moduleEquiv.toLinearMap))

/-- **Native ULift gives the actual common-universe exact presentation module map.**
For original `F,S,r,m`, this is the actual quotient linear map between the native
lifted original presentation modules, with no universe equality assumption.

Source: actual original presentation quotient map and native ULift module equivalences.
-/
def jointExactCoefficientPresentationMap :
    (ModuleCat.uliftFunctor.{wD, wC} A).obj (coefficientPresentationModule r S m) ⟶
      (ModuleCat.uliftFunctor.{wC, wD} A).obj
        (coefficientPresentationModule (r.map F) (S.map (exactCoefficientFunctor F)) m) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((exactCoefficientPresentationLinearMap F r S m).comp ULift.moduleEquiv.toLinearMap))

private def jointExactPresentationData : ShortComplex.LeftHomologyMapData
    (S.mapNatTrans (jointExactCoefficientTransformation F r m))
    ((S.map (coefficientFunctor r m)).moduleCatLeftHomologyData.map
      (ModuleCat.uliftFunctor.{wD, wC} A))
    (((S.map (exactCoefficientFunctor F)).map
      (coefficientFunctor (r.map F) m)).moduleCatLeftHomologyData.map
        (ModuleCat.uliftFunctor.{wC, wD} A)) where
  φK := jointExactCoefficientCycleMap F r S m
  φH := jointExactCoefficientPresentationMap F r S m
  commi := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply ULift.ext
    rfl
  commf' := by
    simp only [ShortComplex.LeftHomologyData.map_f']
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply ULift.ext
    exact exactCoefficientCycleLinearMap_toCycles F r S m z.down
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply ULift.ext
    rfl

/-- **The actual exact common-universe homology comparison retains the original
presentation square.**
For original `F,S,r,m`, the lifted original native homology map followed by the
target presentation chart equals the source chart followed by the actual lifted
presentation map. The native two ULift homology charts are earned, not supplied.

Source: actual native mapped left-homology data and exact module ULift preservation.
-/
theorem jointNativeExactCoefficientHomology_presentation :
    (jointNativeExactCoefficientHomologyTransformation F r m).app S ≫
        (ModuleCat.uliftFunctor.{wC, wD} A).map
          (coefficientHomologyPresentationIso (r.map F) (S.map (exactCoefficientFunctor F)) m).hom =
      (ModuleCat.uliftFunctor.{wD, wC} A).map
          (coefficientHomologyPresentationIso r S m).hom ≫
        jointExactCoefficientPresentationMap F r S m := by
  rw [jointNativeExactCoefficientHomologyTransformation_app]
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq
      (hl := (S.map (coefficientFunctor r m)).moduleCatLeftHomologyData),
    ShortComplex.LeftHomologyData.mapHomologyIso_eq
      (hl := ((S.map (exactCoefficientFunctor F)).map
        (coefficientFunctor (r.map F) m)).moduleCatLeftHomologyData)]
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id]
  rw [(jointExactPresentationData F r S m).homologyMap_comm]
  simp [Category.assoc]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
