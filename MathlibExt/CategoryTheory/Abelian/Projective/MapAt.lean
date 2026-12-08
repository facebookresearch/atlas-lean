/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Mapping one projective resolution

An additive functor can send a particular projective resolution to a
projective resolution without preserving homology globally. The required
data are projectivity of its mapped terms and the quasi-isomorphism of
its mapped augmentation. These conditions concern the specified resolution.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [CategoryWithHomology D]

/-- Map the specified resolution using its projective terms and its mapped augmentation. -/
@[simps complex π]
def mapProjectiveResolutionAt (F : C ⥤ D) [F.Additive] {X : C}
    (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X)) :
    ProjectiveResolution (F.obj X) where
  complex := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  projective := hprojective
  π := (F.mapHomologicalComplex (.down ℕ)).map P.π ≫
    (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X
  quasiIso := haugmentation

/-- For a projective source object, an additive functor preserves the specified augmentation
because it preserves its augmented homotopy equivalence with the self resolution. -/
theorem mappedAugmentationQuasiIso_of_projective_source [Abelian C]
    (F : C ⥤ D) [F.Additive] {X : C} [Projective X] (P : ProjectiveResolution X) :
    QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X) := by
  let e := ProjectiveResolution.homotopyEquiv P (ProjectiveResolution.self X)
  have he : e.hom = P.π := by
    simpa only [e, ProjectiveResolution.self, Category.comp_id] using
      ProjectiveResolution.homotopyEquiv_hom_π P (ProjectiveResolution.self X)
  have hq : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map P.π) := by
    rw [← he]
    exact (F.mapHomotopyEquiv e).quasiIso_hom
  letI := hq
  infer_instance

end CategoryTheory.Functor
