/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.NormalizedSkewComparison
public import MathlibExt.CategoryTheory.Monoidal.LocalSkewPrimitivePoints

/-!
# Normalized comparisons into native bimonoid and Hopf images

The general local comonoid image and the native bimonoid image have the
same actual carrier. Cancellation against their shared tensor and unit
comparisons proves a comonoid isomorphism. Native skew and quotient maps
then identify the two normalized targets. This receives the general
comparison into the existing native bimonoid, and hence Hopf, carrier.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ComonObj

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]
  (A : Bimon C) [IsIso (μ F A.X.X A.X.X)] [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]

/-- The actual comparison equations identify the general and native comonoid images. -/
def coalgebraFromGeneralIso :
    ComonObj.LaxImage.coalgebra F A.X.X ≅ Comon.mk (object F A).X.X :=
  Comon.mkIso (Iso.refl _)
    (by
      apply (cancel_mono (ε F)).mp
      rw [Category.id_comp, object_counit_unitMap, ComonObj.LaxImage.counit_unitMap])
    (by
      apply (cancel_mono (μ F A.X.X A.X.X)).mp
      rw [Category.id_comp, object_comul_tensorator, ComonObj.LaxImage.comul_tensorator])

local instance coalgebraCarrier_isIso : IsIso ((coalgebraFromGeneralIso F A).hom.hom) := by
  change IsIso ((Comon.forget D).map (coalgebraFromGeneralIso F A).hom)
  infer_instance

variable [HasKernels C] [HasKernels D] [HasCokernels C] [HasCokernels D]

/-- The actual coalgebra isomorphism induces the native map of the two skew targets. -/
def skewFromGeneral (g h : 𝟙_ C ⟶ A.X.X) :
    ComonObj.SkewPrimitives.object
      (show 𝟙_ D ⟶ (ComonObj.LaxImage.coalgebra F A.X.X).X from skewPoint F g)
      (show 𝟙_ D ⟶ (ComonObj.LaxImage.coalgebra F A.X.X).X from skewPoint F h) ⟶
    ComonObj.SkewPrimitives.object
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  ComonObj.SkewPrimitives.map _ _ _ _ (coalgebraFromGeneralIso F A).hom.hom
    (by change skewPoint F g ≫ 𝟙 (F.obj A.X.X) = skewPoint F g; simp)
    (by change skewPoint F h ≫ 𝟙 (F.obj A.X.X) = skewPoint F h; simp)

instance skewFromGeneral_isIso (g h : 𝟙_ C ⟶ A.X.X) : IsIso (skewFromGeneral F A g h) := by
  unfold skewFromGeneral ComonObj.SkewPrimitives.map
  infer_instance

attribute [local instance] ComonObj.instTensorUnit

variable (g h : 𝟙_ C ⟶ A.X.X) [IsComonHom g] [IsComonHom h]

/-- The native point-difference quotient carries the actual target comparison. -/
def normalizedFromGeneral :
    ComonObj.SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (ComonObj.LaxImage.coalgebra F A.X.X).X from skewPoint F g)
      (show 𝟙_ D ⟶ (ComonObj.LaxImage.coalgebra F A.X.X).X from skewPoint F h) ⟶
    ComonObj.SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  ComonObj.SkewPrimitives.normalizedMap _ _ _ _ (coalgebraFromGeneralIso F A).hom.hom
    (by change skewPoint F g ≫ 𝟙 (F.obj A.X.X) = skewPoint F g; simp)
    (by change skewPoint F h ≫ 𝟙 (F.obj A.X.X) = skewPoint F h; simp)

instance normalizedFromGeneral_isIso : IsIso (normalizedFromGeneral F A g h) := by
  unfold normalizedFromGeneral ComonObj.SkewPrimitives.normalizedMap
  change IsIso (cokernel.map _ _ _ (skewFromGeneral F A g h) _)
  infer_instance

variable [PreservesColimit (parallelPair (ComonObj.SkewPrimitives.difference g h) 0) F]

/-- Selected cokernel preservation receives the general normalized map in the native bimonoid target. -/
def normalizedComparison : F.obj (ComonObj.SkewPrimitives.normalized g h) ⟶
    ComonObj.SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  ComonObj.LaxImage.normalizedComparison F A.X.X g h ≫ normalizedFromGeneral F A g h

variable [PreservesLimit (parallelPair (ComonObj.SkewPrimitives.equation g h) 0) F]

/-- Both actual selected preservation results earn the native bimonoid target isomorphism. -/
def normalizedIso : F.obj (ComonObj.SkewPrimitives.normalized g h) ≅
    ComonObj.SkewPrimitives.normalized
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F g)
      (show 𝟙_ D ⟶ (object F A).X.X from skewPoint F h) :=
  ComonObj.LaxImage.normalizedIso F A.X.X g h ≪≫ asIso (normalizedFromGeneral F A g h)

/-- Its forward map is the already constructed native normalized comparison. -/
theorem normalizedIso_hom : (normalizedIso F A g h).hom = normalizedComparison F A g h := rfl

end CategoryTheory.Bimon.LocalImage
