/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendComposition
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberOutgoingBoundaryObstruction

/-!
# The incoming-boundary obstruction survives further closed extension

Nonnegative cochains first embed into integer cochains and then into
step-two integer cochains by multiplication by 2. The second image is
incoming- and outgoing-closed, but the composite still has the incoming
ambient predecessor -2 outside its image at zero. The successively
extended original identity cofiber stays noncontractible. The cofiber of
the composite extended identity is contractible through the genuine
native integer contraction and the valid second-stage comparisons.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberBoundaryIndices

namespace HomotopyCofiberComposedOutgoingObstruction

abbrev firstEmbedding := ComplexShape.embeddingUpNat
abbrev finalShape := ComplexShape.up' (2 : ℤ)

def secondEmbedding : (ComplexShape.up ℤ).Embedding finalShape :=
  ComplexShape.Embedding.mk' _ _ (fun i : ℤ => 2 * i)
    (by intro i j h; omega)
    (by intro i j; dsimp [finalShape, ComplexShape.up, ComplexShape.up']; omega)

instance : secondEmbedding.IsRelIff := by
  dsimp [secondEmbedding]
  infer_instance

instance : secondEmbedding.IsTruncGE where
  mem_next {j k} h := by
    refine ⟨j + 1, ?_⟩
    change 2 * j + 2 = k at h
    change 2 * (j + 1) = k
    omega

instance : secondEmbedding.IsTruncLE where
  mem_prev {i j} h := by
    refine ⟨j - 1, ?_⟩
    change i + 2 = 2 * j at h
    change 2 * (j - 1) = i
    omega

abbrev compositeEmbedding := firstEmbedding.comp secondEmbedding
abbrev X := HomotopyCofiberOutgoingBoundaryObstruction.X
abbrev sourceK := HomotopyCofiberOutgoingBoundaryObstruction.sourceK
abbrev originalExtendedK := HomotopyCofiberOutgoingBoundaryObstruction.extendedK
abbrev oldIdentityCone := HomotopyCofiberOutgoingBoundaryObstruction.extendedIdentityCone
abbrev doubleExtendedK := originalExtendedK.extend secondEmbedding
abbrev doubleIdentityArrow :=
  HomologicalComplex.extendMap (HomologicalComplex.extendMap (𝟙 X) firstEmbedding) secondEmbedding
abbrev doubleIdentityCone := homotopyCofiber doubleIdentityArrow
abbrev compositeIdentityCone :=
  homotopyCofiber (HomologicalComplex.extendMap (𝟙 X) compositeEmbedding)

example : compositeEmbedding.IsTruncGE := inferInstance

/-- The missing incoming edge at the original boundary persists through
the second closed embedding; composition does not create incoming closure. -/
theorem composite_not_incomingClosed : ¬ compositeEmbedding.IsTruncLE := by
  intro h
  letI := h
  have hr : finalShape.Rel (-2) (compositeEmbedding.f 0) := by
    change (-2 : ℤ) + 2 = 2 * (0 : ℤ)
    omega
  obtain ⟨i, hi⟩ := compositeEmbedding.mem_prev hr
  change 2 * (i : ℤ) = -2 at hi
  omega

theorem doubleExtendedK_not_contractible : ¬ Nonempty (Homotopy (𝟙 doubleExtendedK) 0) := by
  rintro ⟨h⟩
  have he : Homotopy (HomologicalComplex.extendMap (𝟙 originalExtendedK) secondEmbedding)
      (HomologicalComplex.extendMap (0 : originalExtendedK ⟶ originalExtendedK) secondEmbedding) := by
    simpa only [HomologicalComplex.extendMap_id, HomologicalComplex.extendMap_zero] using h
  exact HomotopyCofiberOutgoingBoundaryObstruction.extendedK_not_contractible ⟨he.ofExtend⟩

/-- Only the valid incoming-closed second-stage canonical cofiber comparison
is used to transport the existing integer identity contraction. -/
def secondStageComparison : doubleIdentityCone ≅ oldIdentityCone.extend secondEmbedding := by
  simpa only [HomologicalComplex.extendMap_id] using
    extendIso (𝟙 HomotopyCofiberOutgoingBoundaryObstruction.extendedX) secondEmbedding

/-- The cofiber functor applies to the actual native composite-extension
arrow isomorphism even though the first image is not incoming-closed. -/
def arrowCofiberComparison : doubleIdentityCone ≅ compositeIdentityCone :=
  (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := finalShape)).mapIso
    (extendCompArrowIso firstEmbedding secondEmbedding (𝟙 X))

def extendedIntegerContraction : Homotopy (𝟙 (oldIdentityCone.extend secondEmbedding)) 0 := by
  simpa only [HomologicalComplex.extendMap_id, HomologicalComplex.extendMap_zero] using
    (HomotopyCofiberOutgoingBoundaryObstruction.integerIdentityContraction.extend secondEmbedding)

def doubleIdentityContraction : Homotopy (𝟙 doubleIdentityCone) 0 := by
  have h := (extendedIntegerContraction.compLeft secondStageComparison.hom).compRight
    secondStageComparison.inv
  simpa only [Category.comp_id, Category.assoc, Iso.hom_inv_id, comp_zero, zero_comp] using h

def compositeIdentityContraction : Homotopy (𝟙 compositeIdentityCone) 0 := by
  have h := (doubleIdentityContraction.compLeft arrowCofiberComparison.inv).compRight
    arrowCofiberComparison.hom
  simpa only [Category.comp_id, Category.assoc, Iso.inv_hom_id, comp_zero, zero_comp] using h

/-- The actual obstruction excludes a cofiber extension comparison after
composition, despite the genuine comparison of the two extended arrows. -/
theorem no_composite_cofiber_extension_comparison :
    ¬ Nonempty (doubleExtendedK ≅ compositeIdentityCone) := by
  rintro ⟨i⟩
  have h := (compositeIdentityContraction.compLeft i.hom).compRight i.inv
  have hc : Homotopy (𝟙 doubleExtendedK) 0 := by
    simpa only [Category.comp_id, Category.assoc, Iso.hom_inv_id, comp_zero, zero_comp] using h
  exact doubleExtendedK_not_contractible ⟨hc⟩

example : ¬ compositeEmbedding.IsTruncLE := composite_not_incomingClosed
example : ¬ Nonempty (doubleExtendedK ≅ compositeIdentityCone) :=
  no_composite_cofiber_extension_comparison

end HomotopyCofiberComposedOutgoingObstruction
