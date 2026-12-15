/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageUniformColimit
public import MathlibExt.Algebra.Homology.FilteredColimitExhaustion

/-!
# Exhaustive colimits of coradical stages

The original coradical-stage inclusion cocone is colimiting for an
elementwise conilpotent coaugmented comonoid. Each degree is the union of
its monic stage inclusions, so the native filtered-colimit criterion applies
degreewise. The resulting colimit isomorphism retains those inclusions and
commutes with the stage maps of coaugmentation-preserving comonoid morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]
variable [∀ X Y : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor X Y]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
variable [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]

variable {C D : CochainComplex (ModuleCat.{u} R) ℤ} [ComonObj C] [ComonObj D]

/-- Elementwise conilpotence makes the original stage-inclusion cocone
colimiting. -/
def IsConilpotent.stageCoconeIsColimit
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsConilpotent η Δbar) :
    IsColimit (IsInFilt.stageUniformCocone Δbar) := by
  apply HomologicalComplex.filteredCoconeIsColimitOfDegreewiseMonoExhaustive
    (ComplexShape.up ℤ) (IsInFilt.stageDiagram Δbar)
    (IsInFilt.stageUniformCocone Δbar)
  · intro n i
    change Mono ((IsInFilt.stageSubcomplexι Δbar n).f i)
    infer_instance
  · intro i x
    exact IsConilpotent.exists_mem_stageSubcomplex η Δbar h i x

/-- The native colimit of all original coradical stages is the original
complex under elementwise conilpotence. -/
def IsConilpotent.stageColimitIso
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsConilpotent η Δbar) :
    colimit (IsInFilt.stageDiagram Δbar) ≅ C :=
  (colimit.isColimit (IsInFilt.stageDiagram Δbar)).coconePointUniqueUpToIso
    (IsConilpotent.stageCoconeIsColimit η Δbar h)

/-- The colimit comparison preserves each original stage inclusion. -/
@[reassoc (attr := simp)]
theorem IsConilpotent.stageColimitIso_ι_hom
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsConilpotent η Δbar) (n : ℕ) :
    colimit.ι (IsInFilt.stageDiagram Δbar) n ≫ (h.stageColimitIso η Δbar).hom =
      IsInFilt.stageSubcomplexι Δbar n := by
  exact (colimit.isColimit (IsInFilt.stageDiagram Δbar)).comp_coconePointUniqueUpToIso_hom
    (IsConilpotent.stageCoconeIsColimit η Δbar h) n

/-- The original stage-colimit comparison is natural under
coaugmentation-preserving comonoid morphisms. -/
theorem IsConilpotent.stageColimitIso_naturality
    {ηC : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hC : IsConilpotent ηC ΔbarC) (hD : IsConilpotent ηD ΔbarD)
    (f : C ⟶ D) [IsComonHom f] (hη : ηC ≫ f = ηD) :
    colimMap (stageDiagramMap hC.1 hD.1 f hη) ≫ (hD.stageColimitIso ηD ΔbarD).hom =
      (hC.stageColimitIso ηC ΔbarC).hom ≫ f := by
  apply colimit.hom_ext
  intro n
  calc
    colimit.ι (IsInFilt.stageDiagram ΔbarC) n ≫
        (colimMap (stageDiagramMap hC.1 hD.1 f hη) ≫
          (hD.stageColimitIso ηD ΔbarD).hom) =
        (stageDiagramMap hC.1 hD.1 f hη).app n ≫
          IsInFilt.stageSubcomplexι ΔbarD n := by
      simp only [ι_colimMap_assoc, Category.assoc, IsConilpotent.stageColimitIso_ι_hom]
    _ = IsInFilt.stageSubcomplexι ΔbarC n ≫ f := by
      exact stageKernelMap_ι hC.1 hD.1 f hη n
    _ = colimit.ι (IsInFilt.stageDiagram ΔbarC) n ≫
        ((hC.stageColimitIso ηC ΔbarC).hom ≫ f) := by
      rw [← Category.assoc, IsConilpotent.stageColimitIso_ι_hom]

end CochainComplex
