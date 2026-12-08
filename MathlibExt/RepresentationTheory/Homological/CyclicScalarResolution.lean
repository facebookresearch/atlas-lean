/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.RepresentationTheory.ChangeOfRings.ScalarAdjunction
public import MathlibExt.CategoryTheory.Abelian.Projective.MapAt
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Scalar extension of the cyclic projective resolution

The underlying module of the trivial source representation is the scalar
ring, which is projective. Forgetting its cyclic resolution gives a
projective module resolution, with free group-ring terms. Its augmentation
is homotopy equivalent to the self resolution of that scalar module.

An additive scalar extension preserves this homotopy equivalence. The
forgetful comparison and reflection of quasi-isomorphisms then give the
mapped representation augmentation. This argument concerns the specified
source and does not require flatness of the new scalar ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped MonoidAlgebra

universe u

namespace Rep

variable {R S G : Type u} [CommRing R] [CommRing S] [Monoid G] (f : R →+* S)

/-- Forget a representation resolution whose underlying terms are projective modules. -/
def underlyingProjectiveResolution {X : Rep.{u} R G} (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective
      ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj (P.complex.X n))) :
    ProjectiveResolution ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj X) :=
  (forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).mapProjectiveResolutionAt P hprojective (by
    infer_instance)

/-- Scalar extension preserves this augmentation when its underlying source module is projective. -/
theorem scalarExtension_augmentation_quasiIso {X : Rep.{u} R G}
    (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective
      ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj (P.complex.X n)))
    [Projective ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj X)] :
    QuasiIso (((scalarExtension (G := G) f).mapHomologicalComplex (.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex (scalarExtension (G := G) f)
        (.down ℕ) 0).hom.app X) := by
  let U := underlyingProjectiveResolution P hprojective
  have hmodule := Functor.mappedAugmentationQuasiIso_of_projective_source
    (ModuleCat.extendScalars.{u, u, u} f) U
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (Rep.{u} S G) (ModuleCat.{u} S))).mp
  have heq :
      ((forget₂ (Rep.{u} S G) (ModuleCat.{u} S)).mapHomologicalComplex (.down ℕ)).map
        (((scalarExtension (G := G) f).mapHomologicalComplex (.down ℕ)).map P.π ≫
          (HomologicalComplex.singleMapHomologicalComplex (scalarExtension (G := G) f)
            (.down ℕ) 0).hom.app X) =
      ((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.down ℕ)).map U.π ≫
        (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} f)
          (.down ℕ) 0).hom.app ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj X) := by
    apply HomologicalComplex.to_single_hom_ext
    simp only [U, underlyingProjectiveResolution, Functor.mapProjectiveResolutionAt,
      Functor.map_comp, HomologicalComplex.comp_f]
    rfl
  rw [heq]
  exact hmodule

end Rep

namespace Rep.FiniteCyclicGroup

variable {R S G : Type u} [CommRing R] [CommRing S] [CommGroup G] [Fintype G]
  (f : R →+* S) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- The underlying terms of the cyclic resolution are the free scalar group-ring modules. -/
theorem resolution_underlying_projective (n : ℕ) :
    Projective ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj
      ((resolution R g hg).complex.X n)) :=
  inferInstanceAs (Projective (ModuleCat.of R R[G]))

/-- The cyclic source ring is projective as an underlying scalar module. -/
theorem trivial_underlying_projective :
    Projective ((forget₂ (Rep.{u} R G) (ModuleCat.{u} R)).obj (trivial R G R)) :=
  inferInstanceAs (Projective (ModuleCat.of R R))

/-- The particular cyclic augmentation remains a quasi-isomorphism after scalar extension. -/
theorem resolution_scalar_augmentation_quasiIso :
    QuasiIso (((scalarExtension (G := G) f).mapHomologicalComplex (.down ℕ)).map
        (resolution R g hg).π ≫
      (HomologicalComplex.singleMapHomologicalComplex (scalarExtension (G := G) f)
        (.down ℕ) 0).hom.app (trivial R G R)) := by
  letI := trivial_underlying_projective (R := R) (G := G)
  exact scalarExtension_augmentation_quasiIso f (resolution R g hg)
    (resolution_underlying_projective g hg)

/-- The mapped cyclic terms are projective representations under the scalar adjunction. -/
theorem resolution_scalar_projective_terms (n : ℕ) :
    Projective ((scalarExtension (G := G) f).obj ((resolution R g hg).complex.X n)) := by
  letI := (resolution R g hg).projective n
  infer_instance

/-- Scalar extension of this cyclic resolution is a projective resolution of its tensor source. -/
def scalarProjectiveResolution :
    ProjectiveResolution ((scalarExtension (G := G) f).obj (trivial R G R)) :=
  (scalarExtension (G := G) f).mapProjectiveResolutionAt (resolution R g hg)
    (resolution_scalar_projective_terms f g hg) (resolution_scalar_augmentation_quasiIso f g hg)

/-- Identify the tensor source with the trivial target scalar ring in the mapped resolution. -/
def scalarCyclicResolution : ProjectiveResolution (trivial S G S) where
  complex := (scalarProjectiveResolution f g hg).complex
  projective := (scalarProjectiveResolution f g hg).projective
  π := (scalarProjectiveResolution f g hg).π ≫
    (ChainComplex.single₀ (Rep.{u} S G)).map (scalarExtensionTrivialIso (G := G) f).hom
  quasiIso := by infer_instance

/-- The mapped cyclic model has an augmented comparison with the native target cyclic resolution. -/
def scalarNativeCyclicComparison :
    HomotopyEquiv (scalarCyclicResolution f g hg).complex (resolution S g hg).complex :=
  ProjectiveResolution.homotopyEquiv (scalarCyclicResolution f g hg) (resolution S g hg)

/-- The forward comparison retains the actual mapped augmentation and trivial-source identification. -/
@[reassoc]
theorem scalarNativeCyclicComparison_hom_π :
    (scalarNativeCyclicComparison f g hg).hom ≫ (resolution S g hg).π =
      (scalarProjectiveResolution f g hg).π ≫
        (ChainComplex.single₀ (Rep.{u} S G)).map (scalarExtensionTrivialIso (G := G) f).hom :=
  ProjectiveResolution.homotopyEquiv_hom_π (scalarCyclicResolution f g hg) (resolution S g hg)

end Rep.FiniteCyclicGroup
