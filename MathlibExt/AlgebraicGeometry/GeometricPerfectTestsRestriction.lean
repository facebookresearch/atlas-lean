/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

/-!
# Restriction to all native perfect tests

Precomposition with the opposite of the perfect-test inclusion restricts a module and each
homogeneous natural family. Its signed naturality is the original naturality applied to the
image of a morphism; the differential, identity and composition are computed pointwise.
-/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))

local notation "𝕜" => LargeScalar T.ring
local notation "Perf" => perfectDGCategory O L J R S
local notation "QCoh" => qcohDGCategory O L J R S
local notation "incl" => perfectIntoQCoh O L J R S

private def restrictHom (M N : RightModule 𝕜 QCoh) (n : ℤ) :
    DGHom 𝕜 n M N →ₗ[𝕜] DGHom 𝕜 n (restrictModule incl M) (restrictModule incl N) :=
  let values := LinearMap.pi fun x : Perfᵒᵖ ↦
    DGFunctor.dgApp 𝕜 (F := M) (G := N) n (op ((incl).obj x.unop))
  (DGFunctor.dgHomEquiv 𝕜 _ _ n).symm.toLinearMap ∘ₗ values.codRestrict
    (DGFunctor.natTransSubmodule (restrictModule incl M) (restrictModule incl N) n) (by
      intro a
      rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_def]
      intro X Y p m g h₁ h₂
      simpa only [values, LinearMap.pi_apply, restrictModule, EnrichedFunctor.comp_dgMap,
        EnrichedFunctor.op_obj] using!
        DGFunctor.dgComp_dgMap_dgApp 𝕜 a ((EnrichedFunctor.op (V := Cochains 𝕜) incl).dgMap p g)
          h₁ h₂)

local notation "res" => restrictHom O L J R D T S

private theorem restrictHom_app (M N : RightModule 𝕜 QCoh) (n : ℤ) (a : DGHom 𝕜 n M N)
    (x : Perfᵒᵖ) :
    DGFunctor.dgApp 𝕜 n x (res M N n a) = DGFunctor.dgApp 𝕜 n (op ((incl).obj x.unop)) a :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply 𝕜 _ x

local notation "resApp" => restrictHom_app O L J R D T S

private theorem restrictHom_d {M N : RightModule 𝕜 QCoh} (n : ℤ) (a : DGHom 𝕜 n M N) :
    res M N (n + 1) (dgDifferential 𝕜 n a) = dgDifferential 𝕜 n (res M N n a) :=
  DGFunctor.dgHom_ext 𝕜 fun x ↦
    ((resApp M N _ _ x).trans (DGFunctor.dgApp_dgDifferential 𝕜 a _)).trans
      ((DGFunctor.dgApp_dgDifferential 𝕜 (res M N n a) x).trans
        (congrArg (dgDifferential 𝕜 n) (resApp M N n a x))).symm

private theorem restrictHom_id (M : RightModule 𝕜 QCoh) :
    res M M 0 (dgId 𝕜 M) = dgId 𝕜 (restrictModule incl M) :=
  DGFunctor.dgHom_ext 𝕜 fun x ↦
    ((resApp M M 0 _ x).trans (DGFunctor.dgApp_dgId 𝕜 M _)).trans
      (DGFunctor.dgApp_dgId 𝕜 (restrictModule incl M) x).symm

private theorem restrictHom_comp {M N P : RightModule 𝕜 QCoh} {p q r : ℤ}
    (a : DGHom 𝕜 p M N) (b : DGHom 𝕜 q N P) (h : p + q = r) :
    res M P r (dgComp 𝕜 a b h) = dgComp 𝕜 (res M N p a) (res N P q b) h :=
  DGFunctor.dgHom_ext 𝕜 fun x ↦
    ((resApp M P r _ x).trans (DGFunctor.dgApp_dgComp 𝕜 a b h _)).trans
      ((DGFunctor.dgApp_dgComp 𝕜 (res M N p a) (res N P q b) h x).trans
        (congrArg₂ (fun s t ↦ dgComp 𝕜 s t h) (resApp M N p a x) (resApp N P q b x))).symm

/-- Native enriched restriction fixes every original module value and every homogeneous component.
-/
def native_all_perfect_tests_restriction :
    RestrictionModel (perfectIntoQCoh O L J R S) where
  functor := EnrichedFunctor.ofDGMap (restrictModule incl) (fun {M N} ↦ res M N)
    (restrictHom_d O L J R D T S) (restrictHom_id O L J R D T S) (restrictHom_comp O L J R D T S)
  object_eq _ := rfl
  component_eq M N n a x := heq_of_eq <|
    (congrArg (DGFunctor.dgApp 𝕜 (F := restrictModule incl M) (G := restrictModule incl N) n x)
      (EnrichedFunctor.dgMap_ofDGMap (restrictModule incl) (fun {M N} ↦ res M N)
        (restrictHom_d O L J R D T S) (restrictHom_id O L J R D T S)
        (restrictHom_comp O L J R D T S) n a)).trans (resApp M N n a x)

end WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted
