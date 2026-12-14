/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialInfinityEdge
public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteColumns
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientInfinity

/-!
# The zero-column edge from the original product-total cohomology

Nonnegative resolution support identifies the original zeroth tail with the
chosen full total and kills the genuine incoming infinity boundaries at
`(0,q)`. Its homology-image grade maps to genuine infinity and then, through
the original first-stage projection, to the actual second page. Every map
commutes with additive coefficient transformations; no convergence or model
comparison is supplied as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence
open HomologicalComplex HomologicalComplex₂

universe u v uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

/-- Nonnegative resolution support makes the original zeroth-tail inclusion invertible. -/
theorem zeroTailInclusion_isIso : IsIso (K.dualResolutionTailInclusion 0) := by
  letI (i : ℤ) : (K.X i).IsStrictlySupported (resolutionTailEmbedding 0) :=
    { isZero := fun j hj => hz i j (by
        by_contra h
        obtain ⟨m, rfl⟩ := Int.le.dest (show 0 ≤ j by omega)
        exact hj m (by simp only [resolutionTailEmbedding_f, zero_add])) }
  letI (i : ℤ) : IsIso ((K.resolutionTailProjection 0).f i) := by
    change IsIso ((K.X i).πStupidTrunc (resolutionTailEmbedding 0))
    infer_instance
  letI : IsIso (K.resolutionTailProjection 0) := by
    apply HomologicalComplex.Hom.isIso_of_components
  letI := K.hasTotal_resolutionTail 0
  let e := total.mapIso (e := asIso (K.resolutionTailProjection 0)) (c₁₂ := .down ℤ)
  change IsIso ((HomologicalComplex.unopFunctor D (.down ℤ)).map e.hom.op)
  infer_instance

/-- The original zeroth tail also identifies its homology with full-total cohomology. -/
theorem zeroTailHomology_isIso (q : ℤ) : IsIso (toTotal K 0 q) := by
  letI := zeroTailInclusion_isIso K hz
  change IsIso ((HomologicalComplex.homologyFunctor D (.up ℤ) q).map
    (K.dualResolutionTailInclusion 0))
  infer_instance

/-- The quotient to the zero-column grade uses the actual tail-to-total homology inverse. -/
def totalToZeroGrade (q : ℤ) : K.dualResolutionTotal.homology q ⟶ grade K 0 q := by
  letI := zeroTailHomology_isIso K hz q
  exact inv (toTotal K 0 q) ≫ factorThruImage (toTotal K 0 q) ≫ cokernel.π (imageStep K 0 q)

/-- The grade quotient retains the original tail-homology quotient projection. -/
@[reassoc]
theorem totalToZeroGrade_fromTail (q : ℤ) :
    toTotal K 0 q ≫ totalToZeroGrade K hz q =
      factorThruImage (toTotal K 0 q) ≫ cokernel.π (imageStep K 0 q) := by
  letI := zeroTailHomology_isIso K hz q
  simp only [totalToZeroGrade, Category.assoc, IsIso.hom_inv_id_assoc]

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]

/-- At resolution degree zero the genuine infinite-boundary object is zero,
by its earned stabilization at the kernel of the initial identity. -/
theorem zeroColumnInfinityBoundaries_isZero (q : ℤ) :
    IsZero (initialPageBoundariesInfinity K.dualResolutionTailSpectralSequence (0, q) : D) := by
  rw [initialBoundariesInfinity_eq_finite K hz 0 q]
  let X := (K.dualResolutionTailSpectralSequence.page 1 le_rfl).X (0, q)
  change IsZero (Subobject.mk (kernel.ι (𝟙 X) ≫ 𝟙 X) : D)
  exact (isZero_kernel_of_mono (𝟙 X)).of_iso
    (Subobject.underlyingIso (kernel.ι (𝟙 X) ≫ 𝟙 X))

end HomologicalComplex₂.ResolutionProductTailCommonBoundary

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

open ResolutionProductTailCommonBoundary

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => ((F.op.mapHomologicalComplex (.down ℤ)).
  mapHomologicalComplex (.down ℤ)).obj K
local notation "KG" => ((G.op.mapHomologicalComplex (.down ℤ)).
  mapHomologicalComplex (.down ℤ)).obj K
local notation "hF" => (fun i j h => F.op.map_isZero (hz i j h))
local notation "hG" => (fun i j h => G.op.map_isZero (hz i j h))

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]

/-- The full-total quotient to the actual zero-column grade preserves coefficients. -/
@[reassoc]
theorem totalToZeroGrade_naturality (q : ℤ) :
    homologyMap (totalMap K α) q ≫ totalToZeroGrade KG hG q =
      totalToZeroGrade KF hF q ≫ gradeMap K α 0 q := by
  letI := zeroTailHomology_isIso KF hF q
  apply (cancel_epi (toTotal KF 0 q)).1
  have h : toTotal KF 0 q ≫ homologyMap (totalMap K α) q =
      homologyMap (tailMap K α 0) q ≫ toTotal KG 0 q := by
    rw [toTotal, toTotal, ← homologyMap_comp, ← homologyMap_comp,
      tailMap_inclusion K α 0]
  rw [← Category.assoc, h, Category.assoc]
  simp only [totalToZeroGrade_fromTail, totalToZeroGrade_fromTail_assoc]
  simpa only [Category.assoc] using (gradeMap_fromOriginal K α 0 q).symm

/-- The original total-cohomology edge lands in the actual native second page at `(0,q)`. -/
def zeroColumnTotalEdge (q : ℤ) : KF.dualResolutionTotal.homology q ⟶
    (KF.dualResolutionTailSpectralSequence.page 2).X (0, q) :=
  totalToZeroGrade KF hF q ≫ gradeToInfinity (F := F) K hz 0 q ≫
    initialInfinityEdge KF.dualResolutionTailSpectralSequence (0, q) 1
      (zeroColumnInfinityBoundaries_isZero KF hF q)

/-- The actual edge square commutes with the original total and native page-two maps. -/
@[reassoc]
theorem zeroColumnTotalEdge_naturality (q : ℤ) :
    homologyMap (totalMap K α) q ≫ zeroColumnTotalEdge (F := G) K hz q =
      zeroColumnTotalEdge (F := F) K hz q ≫
        ((spectralSequenceMap K α).hom 2 (by omega)).f (0, q) := by
  dsimp only [zeroColumnTotalEdge]
  rw [← Category.assoc, totalToZeroGrade_naturality K hz α q, Category.assoc,
    gradeToInfinity_naturality_assoc K α hz 0 q]
  have h := initialInfinityEdge_naturality (spectralSequenceMap K α) (0, q) 1
    (zeroColumnInfinityBoundaries_isZero KF hF q)
    (zeroColumnInfinityBoundaries_isZero KG hG q)
  simpa only [infinityMap, Category.assoc] using
    congrArg (fun f => totalToZeroGrade KF hF q ≫ gradeToInfinity (F := F) K hz 0 q ≫ f) h

end HomologicalComplex₂.ResolutionProductTailCoefficient
