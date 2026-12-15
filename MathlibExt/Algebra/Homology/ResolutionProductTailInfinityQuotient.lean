/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityCycles
public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityBoundaries

/-!
# The infinity quotient and its connecting-kernel description

Let D be a locally small, well-powered abelian category with countable
products, coproducts and wide pullbacks, and K an integer bicomplex in Dᵒᵖ
with a total and zero negative resolution rows. The first-page chart sends
infinity cycles to the connecting kernel and infinity boundaries to the
incoming prefix image. Their quotient is its boundary cokernel in the kernel.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D] [HasCountableProducts D]
  [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

local notation "S" => K.dualResolutionTailSpectralSequence

private def ambientSubobjectIso {A B : D} (e : A ≅ B) (P : Subobject A) :
    { i : (P : D) ≅ ((Subobject.map e.hom).obj P : D) //
      i.hom ≫ ((Subobject.map e.hom).obj P).arrow = P.arrow ≫ e.hom } := by
  let Q := (Subobject.map e.hom).obj P
  have hQ : Q = Subobject.mk (P.arrow ≫ e.hom) := by
    calc
      Q = (Subobject.map e.hom).obj (Subobject.mk P.arrow) := by rw [Subobject.mk_arrow]
      _ = _ := by rw [Subobject.map_mk]
  let i := Subobject.isoOfEqMk Q (P.arrow ≫ e.hom) hQ
  have hi : i.hom ≫ (P.arrow ≫ e.hom) = Q.arrow := Subobject.ofLEMk_comp hQ.le
  refine ⟨i.symm, ?_⟩
  apply (cancel_epi i.hom).1
  rw [← Category.assoc, i.hom_inv_id, Category.id_comp, hi]

private def detectedCycleIso (p q : ℤ) :
    (initialPageCyclesInfinity S (p, q) : D) ≅ kernel (inverseConnecting K p (p + q)) := by
  let e := finiteStageFirstLayerIso K p q
  let Z := initialPageCyclesInfinity S (p, q)
  exact (ambientSubobjectIso e Z).1 ≪≫
    Subobject.isoOfEqMk ((Subobject.map e.hom).obj Z)
      (kernel.ι (inverseConnecting K p (p + q))) (initialCyclesInfinity_eq_detectedKernel K p q)

private theorem detectedCycleIso_ι (p q : ℤ) :
    (detectedCycleIso K p q).hom ≫ kernel.ι (inverseConnecting K p (p + q)) =
      (initialPageCyclesInfinity S (p, q)).arrow ≫ (finiteStageFirstLayerIso K p q).hom := by
  simp only [detectedCycleIso, Iso.trans_hom, Category.assoc,
    Subobject.isoOfEqMk_hom, Subobject.ofLEMk_comp]
  exact (ambientSubobjectIso (finiteStageFirstLayerIso K p q)
    (initialPageCyclesInfinity S (p, q))).2

/-- The original infinity cycle representative maps to the detected
kernel, before quotienting by the incoming boundary. -/
def originalInitialInfinityCycleMap (p q : ℤ) :
    (initialPageCyclesInfinity S (p, q) : D) ⟶ kernel (inverseConnecting K p (p + q)) := by
  exact (detectedCycleIso K p q).hom

@[reassoc]
theorem originalInitialInfinityCycleMap_ι (p q : ℤ) :
    originalInitialInfinityCycleMap K p q ≫ kernel.ι (inverseConnecting K p (p + q)) =
      (initialPageCyclesInfinity S (p, q)).arrow ≫ (finiteStageFirstLayerIso K p q).hom :=
  detectedCycleIso_ι K p q

private def imageCokernelIso {U V : D} (t : U ⟶ V) : cokernel t ≅ cokernel (image.ι t) :=
  cokernelIsoOfEq (image.fac t).symm ≪≫ cokernelEpiComp (factorThruImage t) (image.ι t)

private theorem imageCokernelIso_π {U V : D} (t : U ⟶ V) :
    cokernel.π t ≫ (imageCokernelIso t).hom = cokernel.π (image.ι t) := by
  rw [imageCokernelIso, Iso.trans_hom, ← Category.assoc, π_comp_cokernelIsoOfEq_hom]
  exact cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
private theorem imageCokernelIso_inv_π {U V : D} (t : U ⟶ V) :
    cokernel.π (image.ι t) ≫ (imageCokernelIso t).inv = cokernel.π t := by
  apply (cancel_mono (imageCokernelIso t).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (imageCokernelIso_π t).symm

/-- The initial infinity quotient is the quotient by the original
incoming boundary in the detected cycle kernel. -/
def originalInitialInfinityDetectedIso (p q : ℤ) (hp : 0 ≤ p) :
    initialPageInfinity S (p, q) ≅ (commonBoundarySequence K p (p + q)).X₂ := by
  let e := finiteStageFirstLayerIso K p q
  let Z := initialPageCyclesInfinity S (p, q)
  let B := initialPageBoundariesInfinity S (p, q)
  let δ := connecting K p (p + q)
  let λ := finiteComparison K (p + 1) (p + q + 1)
  let κ := CategoryTheory.KernelCompositeBoundaryQuotient.inclusion δ λ
  let b := incomingBoundary K p (p + q)
  let t := b ≫ κ
  let m := kernel.ι (δ ≫ λ)
  let β := b ≫ kernel.ι δ
  have ht : t ≫ m = β := by
    rw [t, Category.assoc, CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι]
  have hZ : (Subobject.map e.hom).obj Z = Subobject.mk m :=
    initialCyclesInfinity_eq_detectedKernel K p q
  have hB : (Subobject.map e.hom).obj B = Subobject.mk (image.ι β) :=
    initialBoundariesInfinity_eq_originalIncoming K hz p q hp
  let eZ' := Subobject.isoOfEqMk ((Subobject.map e.hom).obj Z) m hZ
  let eB' := Subobject.isoOfEqMk ((Subobject.map e.hom).obj B) (image.ι β) hB
  let eZ := detectedCycleIso K p q
  let eB₀ := (ambientSubobjectIso e B).1 ≪≫ eB'
  have heZ : eZ.hom ≫ m = Z.arrow ≫ e.hom := by
    exact detectedCycleIso_ι K p q
  have heB₀ : eB₀.hom ≫ image.ι β = B.arrow ≫ e.hom := by
    rw [eB₀, Iso.trans_hom, Category.assoc, Subobject.ofLEMk_comp hB.le]
    exact (ambientSubobjectIso e B).2
  let F : StrongEpiMonoFactorisation β :=
    { I := image t
      m := image.ι t ≫ m
      e := factorThruImage t
      fac := by rw [← Category.assoc, image.fac]; exact ht
      e_strong_epi := strongEpi_of_epi _ }
  let eI := IsImage.isoExt F.toMonoIsImage (Image.isImage β)
  have heI : eI.hom ≫ image.ι β = image.ι t ≫ m := IsImage.isoExt_hom_m _ _
  have heI' : eI.inv ≫ image.ι t ≫ m = image.ι β := by
    apply (cancel_epi eI.hom).1
    rw [← Category.assoc, eI.hom_inv_id, Category.id_comp, heI]
  let eB := eB₀ ≪≫ eI.symm
  have heB : eB.hom ≫ image.ι t ≫ m = B.arrow ≫ e.hom := by
    rw [eB, Iso.trans_hom, Iso.symm_hom, Category.assoc, heI', heB₀]
  let f := Subobject.ofLE B Z (initialPageBoundariesInfinity_le_cycles S (p, q))
  have hf : f ≫ eZ.hom = eB.hom ≫ image.ι t := by
    apply (cancel_mono m).1
    rw [Category.assoc, heZ, ← Category.assoc, Subobject.ofLE_arrow, Category.assoc, heB]
  let eC := cokernel.mapIso f (image.ι t) eB eZ hf
  let eImage := imageCokernelIso t
  exact eC ≪≫ eImage.symm

@[reassoc]
theorem originalInitialInfinityDetectedIso_π (p q : ℤ) (hp : 0 ≤ p) :
    cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity S (p, q))
        (initialPageCyclesInfinity S (p, q)) (initialPageBoundariesInfinity_le_cycles S (p, q))) ≫
      (originalInitialInfinityDetectedIso K hz p q hp).hom =
        originalInitialInfinityCycleMap K p q ≫ cokernel.π
          (incomingBoundary K p (p + q) ≫
            CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
              (connecting K p (p + q)) (finiteComparison K (p + 1) (p + q + 1))) := by
  simp only [originalInitialInfinityDetectedIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc,
    imageCokernelIso_inv_π, originalInitialInfinityCycleMap]

/-- The same genuine infinity quotient comparison holds at every integer
resolution position; negative positions are zero by the earned layer support. -/
def originalInitialInfinityDetectedIsoAll (p q : ℤ) :
    initialPageInfinity S (p, q) ≅ (commonBoundarySequence K p (p + q)).X₂ := by
  by_cases hp : 0 ≤ p
  · exact originalInitialInfinityDetectedIso K hz p q hp
  · have hp' : p < 0 := by omega
    let Z := initialPageCyclesInfinity S (p, q)
    let B := initialPageBoundariesInfinity S (p, q)
    let f := Subobject.ofLE B Z (initialPageBoundariesInfinity_le_cycles S (p, q))
    have hZ : IsZero (Z : D) := IsZero.of_mono Z.arrow
      (negativePage_isZero K hz p q hp' 1 le_rfl)
    have h∞ : IsZero (initialPageInfinity S (p, q)) :=
      IsZero.of_epi (cokernel.π f) hZ
    let δ := connecting K p (p + q)
    let λ := finiteComparison K (p + 1) (p + q + 1)
    let κ := CategoryTheory.KernelCompositeBoundaryQuotient.inclusion δ λ
    let t := incomingBoundary K p (p + q) ≫ κ
    have hP : IsZero (kernel (δ ≫ λ)) := IsZero.of_mono (kernel.ι (δ ≫ λ))
      (negativeLayerHomology_isZero K hz p (p + q) hp')
    have hQ : IsZero ((commonBoundarySequence K p (p + q)).X₂) :=
      IsZero.of_epi (cokernel.π t) hP
    exact h∞.iso hQ

@[reassoc]
theorem originalInitialInfinityDetectedIsoAll_π (p q : ℤ) :
    cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity S (p, q))
        (initialPageCyclesInfinity S (p, q)) (initialPageBoundariesInfinity_le_cycles S (p, q))) ≫
      (originalInitialInfinityDetectedIsoAll K hz p q).hom =
        originalInitialInfinityCycleMap K p q ≫ cokernel.π
          (incomingBoundary K p (p + q) ≫
            CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
              (connecting K p (p + q)) (finiteComparison K (p + 1) (p + q + 1))) := by
  by_cases hp : 0 ≤ p
  · simpa only [originalInitialInfinityDetectedIsoAll, dif_pos hp] using
      originalInitialInfinityDetectedIso_π K hz p q hp
  · have hZ : IsZero (initialPageCyclesInfinity S (p, q) : D) :=
      IsZero.of_mono (initialPageCyclesInfinity S (p, q)).arrow
        (negativePage_isZero K hz p q (by omega) 1 le_rfl)
    exact hZ.eq_of_src _ _

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
