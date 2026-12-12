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
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

universe u

section

variable {k : Type u} [CommRing k] {C D : DGCat k} (f : C ⟶ D)

private def restrictHom (M N : RightModule k D) (n : ℤ) :
    DGHom k n M N →ₗ[k] DGHom k n (restrictModule f M) (restrictModule f N) :=
  let values := LinearMap.pi fun x : Cᵒᵖ ↦ DGFunctor.dgApp k (F := M) (G := N) n (op (f.obj x.unop))
  (DGFunctor.dgHomEquiv k _ _ n).symm.toLinearMap ∘ₗ values.codRestrict
    (DGFunctor.natTransSubmodule (restrictModule f M) (restrictModule f N) n) (by
      intro a
      rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_def]
      intro X Y p m g h₁ h₂
      simpa only [values, LinearMap.pi_apply, restrictModule, EnrichedFunctor.comp_dgMap,
        EnrichedFunctor.op_obj] using!
        DGFunctor.dgComp_dgMap_dgApp k a ((EnrichedFunctor.op (V := Cochains k) f).dgMap p g) h₁ h₂)

private theorem restrictHom_app (M N : RightModule k D) (n : ℤ) (a : DGHom k n M N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (restrictHom f M N n a) = DGFunctor.dgApp k n (op (f.obj x.unop)) a :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private theorem restrictHom_d {M N : RightModule k D} (n : ℤ) (a : DGHom k n M N) :
    restrictHom f M N (n + 1) (dgDifferential k n a) = dgDifferential k n (restrictHom f M N n a) :=
  DGFunctor.dgHom_ext k fun x ↦
    ((restrictHom_app f M N _ _ x).trans (DGFunctor.dgApp_dgDifferential k a _)).trans
      ((DGFunctor.dgApp_dgDifferential k (restrictHom f M N n a) x).trans
        (congrArg (dgDifferential k n) (restrictHom_app f M N n a x))).symm

private theorem restrictHom_id (M : RightModule k D) :
    restrictHom f M M 0 (dgId k M) = dgId k (restrictModule f M) :=
  DGFunctor.dgHom_ext k fun x ↦
    ((restrictHom_app f M M 0 _ x).trans (DGFunctor.dgApp_dgId k M _)).trans
      (DGFunctor.dgApp_dgId k (restrictModule f M) x).symm

private theorem restrictHom_comp {M N P : RightModule k D} {p q r : ℤ}
    (a : DGHom k p M N) (b : DGHom k q N P) (h : p + q = r) :
    restrictHom f M P r (dgComp k a b h) = dgComp k (restrictHom f M N p a)
      (restrictHom f N P q b) h :=
  DGFunctor.dgHom_ext k fun x ↦
    ((restrictHom_app f M P r _ x).trans (DGFunctor.dgApp_dgComp k a b h _)).trans
      ((DGFunctor.dgApp_dgComp k (restrictHom f M N p a) (restrictHom f N P q b) h x).trans
        (congrArg₂ (fun s t ↦ dgComp k s t h) (restrictHom_app f M N p a x)
          (restrictHom_app f N P q b x))).symm

private def restriction : RestrictionModel f where
  functor := EnrichedFunctor.ofDGMap (restrictModule f) (fun {M N} ↦ restrictHom f M N)
    (restrictHom_d f) (restrictHom_id f) (restrictHom_comp f)
  object_eq _ := rfl
  component_eq M N n a x := heq_of_eq <|
    (congrArg (DGFunctor.dgApp k (F := restrictModule f M) (G := restrictModule f N) n x)
      (EnrichedFunctor.dgMap_ofDGMap (restrictModule f) (fun {M N} ↦ restrictHom f M N)
        (restrictHom_d f) (restrictHom_id f) (restrictHom_comp f) n a)).trans
      (restrictHom_app f M N n a x)
end

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))

/-- Native enriched restriction fixes every original module value and every homogeneous component.
-/
def native_all_perfect_tests_restriction :
    RestrictionModel (perfectIntoQCoh O L J R S) :=
  restriction (perfectIntoQCoh O L J R S)

end WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted
