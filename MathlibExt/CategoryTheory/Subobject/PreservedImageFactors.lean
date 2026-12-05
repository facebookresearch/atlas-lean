/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.SpecificPreservation

/-!
# Image transport from particular preserved factor diagrams

The source image factor is epic and its inclusion monic. Preserving the
cokernel and kernel of those two maps earns the mapped image factorization.
The image comparison and both actual factor equations follow natively.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable {X Y : C} (f : X ⟶ Y)
variable [PreservesColimit (parallelPair (factorThruImage f) 0) F]
  [PreservesLimit (parallelPair (image.ι f) 0) F]

/-- The mapped factor is epic by the specific cokernel preservation hypothesis. -/
instance mappedImage_factor_epi : Epi (F.map (factorThruImage f)) :=
  mapped_epi_of_preserved_cokernel F _

/-- The mapped inclusion is mono by the specific kernel preservation hypothesis. -/
instance mappedImage_inclusion_mono : Mono (F.map (image.ι f)) :=
  mapped_mono_of_preserved_kernel F _

/-- The comparison is the native unique image factorization of F.map f. -/
def preservedImageFactorIso : F.obj (image f) ≅ image (F.map f) :=
  letI : StrongEpi (F.map (factorThruImage f)) := strongEpi_of_epi _
  image.isoStrongEpiMono (F.map (factorThruImage f)) (F.map (image.ι f))
    (by rw [← F.map_comp, image.fac])

@[reassoc]
lemma preservedImageFactorIso_inclusion :
    (preservedImageFactorIso F f).hom ≫ image.ι (F.map f) = F.map (image.ι f) :=
  image.isoStrongEpiMono_hom_comp_ι _ _ _

@[reassoc]
lemma mappedImage_factor_comp_iso :
    F.map (factorThruImage f) ≫ (preservedImageFactorIso F f).hom =
      factorThruImage (F.map f) := by
  apply (cancel_mono (image.ι (F.map f))).1
  rw [Category.assoc, preservedImageFactorIso_inclusion, ← F.map_comp,
    image.fac, image.fac]

end CategoryTheory.Functor
