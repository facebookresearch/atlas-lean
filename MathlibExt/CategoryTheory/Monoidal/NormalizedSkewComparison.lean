/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalCoalgebraPointsNatTrans
public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitiveQuotient

/-!
# Comparisons of normalized skew-primitive quotients

Native cokernel comparison points from `cokernel (F.map δ)` to the image
of the source quotient. The skew comparison gives a second map from that
same presentation to the actual target quotient. This cospan always
exists. Preservation of the selected source cokernel gives the forward
comparison; preservation of the selected skew kernel additionally makes
it an isomorphism. No global exactness is used.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ComonObj

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [IsIso (ε F)]
  [HasKernels C] [HasKernels D] [HasCokernels C] [HasCokernels D]
  (X : C) [ComonObj X] [IsIso (μ F X X)] [IsIso (μ F X (X ⊗ X))]

attribute [local instance] ComonObj.instTensorUnit

variable (g h : 𝟙_ C ⟶ X) [IsComonHom g] [IsComonHom h]

/-- The skew comparison transports the actual source point difference. -/
@[reassoc]
theorem skewComparison_difference :
    ε F ≫ F.map (SkewPrimitives.difference g h) ≫ skewComparison F X g h =
      SkewPrimitives.difference
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) := by
  apply SkewPrimitives.hom_ext
    (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
    (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h)
  rw [Category.assoc, Category.assoc, skewComparison_ι, ← F.map_comp,
    SkewPrimitives.difference_ι, SkewPrimitives.difference_ι,
    Functor.map_sub, Preadditive.comp_sub]
  rfl

/-- The actual mapped point-difference presentation. -/
abbrev normalizedPresentation : D := cokernel (F.map (SkewPrimitives.difference g h))

/-- The always-defined native comparison to the image of the source quotient. -/
def normalizedPresentationToSource :
    normalizedPresentation F X g h ⟶ F.obj (SkewPrimitives.normalized g h) :=
  cokernelComparison (SkewPrimitives.difference g h) F

/-- The actual skew comparison descends from the mapped presentation to the target quotient. -/
def normalizedPresentationToTarget :
    normalizedPresentation F X g h ⟶
      SkewPrimitives.normalized
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  cokernel.map _ _ (inv (ε F)) (skewComparison F X g h) (by
    apply (cancel_epi (ε F)).mp
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc, Category.id_comp]
      using skewComparison_difference F X g h)

/-- The target leg retains the actual skew comparison after presentation projection. -/
@[reassoc (attr := simp)]
theorem π_normalizedPresentationToTarget :
    cokernel.π (F.map (SkewPrimitives.difference g h)) ≫
      normalizedPresentationToTarget F X g h =
    skewComparison F X g h ≫
      SkewPrimitives.π
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
        (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  cokernel.π_desc _ _ _

variable [PreservesColimit (parallelPair (SkewPrimitives.difference g h) 0) F]

/-- Preservation of the selected point-difference cokernel gives the forward quotient comparison. -/
def normalizedComparison : F.obj (SkewPrimitives.normalized g h) ⟶
    SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  (PreservesCokernel.iso F (SkewPrimitives.difference g h)).hom ≫
    normalizedPresentationToTarget F X g h

/-- The forward comparison retains the actual mapped quotient projection. -/
@[reassoc]
theorem map_π_normalizedComparison :
    F.map (SkewPrimitives.π g h) ≫ normalizedComparison F X g h =
      skewComparison F X g h ≫
        SkewPrimitives.π
          (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
          (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) := by
  rw [normalizedComparison, ← Category.assoc, PreservesCokernel.π_iso_hom,
    π_normalizedPresentationToTarget]

variable [PreservesLimit (parallelPair (SkewPrimitives.equation g h) 0) F]

private instance normalizedPresentationToTarget_isIso :
    IsIso (normalizedPresentationToTarget F X g h) := by
  letI : IsIso (skewComparison F X g h) := skewComparison_isIso F X g h
  unfold normalizedPresentationToTarget
  infer_instance

/-- The two actual selected preservation hypotheses earn an isomorphism of normalized quotients. -/
def normalizedIso : F.obj (SkewPrimitives.normalized g h) ≅
    SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F g)
      (show 𝟙_ D ⟶ (coalgebra F X).X from Bimon.LocalImage.skewPoint F h) :=
  PreservesCokernel.iso F (SkewPrimitives.difference g h) ≪≫
    asIso (normalizedPresentationToTarget F X g h)

/-- Its forward map is the already constructed normalized comparison. -/
theorem normalizedIso_hom : (normalizedIso F X g h).hom = normalizedComparison F X g h := rfl

end CategoryTheory.ComonObj.LaxImage
