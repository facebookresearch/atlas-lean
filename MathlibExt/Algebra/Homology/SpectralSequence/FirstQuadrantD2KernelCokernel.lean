/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The low-degree kernel and cokernel of a first-quadrant `d₂`
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

On page two of a nonnegative homological spectral sequence, there is no
differential into `(2,0)` and no differential out of `(0,1)`. The page-three
objects at these coordinates are therefore the kernel and cokernel of
the differential `(2,0) → (0,1)`.

The comparisons use the spectral sequence's successor-page isomorphism
and the homological complex's cycles and opcycles universal properties.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : SpectralSequence C (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1)

/-- The homological transgression on the sequence's second page. -/
def firstQuadrantD2 : (S.page 2).X (2, 0) ⟶ (S.page 2).X (0, 1) :=
  (S.page 2).d (2, 0) (0, 1)

private lemma no_incoming_two_zero (a : ℕ × ℕ) :
    ¬ (ComplexShape.spectralSequenceNat (-2, 1)).Rel a (2, 0) := by
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  omega

private lemma no_outgoing_zero_one (a : ℕ × ℕ) :
    ¬ (ComplexShape.spectralSequenceNat (-2, 1)).Rel (0, 1) a := by
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  omega

/-- The page-three source of the transgression is its kernel. -/
def firstQuadrantD2KernelIso : (S.page 3).X (2, 0) ≅ kernel (firstQuadrantD2 S) := by
  let K := S.page 2
  let c := ComplexShape.spectralSequenceNat (-2, 1)
  have hzero : K.d (c.prev (2, 0)) (2, 0) = 0 :=
    K.shape _ _ (no_incoming_two_zero _)
  have hnext : c.next (2, 0) = (0, 1) :=
    c.next_eq' (by decide)
  exact (S.iso 2 3 (2, 0)).symm ≪≫
    (K.isoHomologyπ (c.prev (2, 0)) (2, 0) rfl hzero).symm ≪≫
    (K.cyclesIsKernel (2, 0) (0, 1) hnext).conePointUniqueUpToIso
      (kernelIsLimit (firstQuadrantD2 S))

/-- The page-three target of the transgression is its cokernel. -/
def firstQuadrantD2CokernelIso : (S.page 3).X (0, 1) ≅ cokernel (firstQuadrantD2 S) := by
  let K := S.page 2
  let c := ComplexShape.spectralSequenceNat (-2, 1)
  have hzero : K.d (0, 1) (c.next (0, 1)) = 0 :=
    K.shape _ _ (no_outgoing_zero_one _)
  have hprev : c.prev (0, 1) = (2, 0) :=
    c.prev_eq' (by decide)
  exact (S.iso 2 3 (0, 1)).symm ≪≫
    K.isoHomologyι (0, 1) (c.next (0, 1)) rfl hzero ≪≫
    (K.opcyclesIsCokernel (2, 0) (0, 1) hprev).coconePointUniqueUpToIso
      (cokernelIsColimit (firstQuadrantD2 S))

/-- The inclusion of the next-page source into the second-page source. -/
def firstQuadrantD2KernelInclusion : (S.page 3).X (2, 0) ⟶ (S.page 2).X (2, 0) :=
  (firstQuadrantD2KernelIso S).hom ≫ kernel.ι (firstQuadrantD2 S)

instance firstQuadrantD2KernelInclusion_mono : Mono (firstQuadrantD2KernelInclusion S) := by
  unfold firstQuadrantD2KernelInclusion
  infer_instance

/-- The quotient of the second-page target onto the next-page target. -/
def firstQuadrantD2CokernelProjection : (S.page 2).X (0, 1) ⟶ (S.page 3).X (0, 1) :=
  cokernel.π (firstQuadrantD2 S) ≫ (firstQuadrantD2CokernelIso S).inv

instance firstQuadrantD2CokernelProjection_epi : Epi (firstQuadrantD2CokernelProjection S) := by
  unfold firstQuadrantD2CokernelProjection
  infer_instance

/-- With no incoming transgression, the native source homology projection is an isomorphism. -/
def firstQuadrantD2SourceHomologyIso : (S.page 2).cycles (2, 0) ≅ (S.page 2).homology (2, 0) :=
  (S.page 2).isoHomologyπ
    ((ComplexShape.spectralSequenceNat (-2, 1)).prev (2, 0)) (2, 0) rfl
    ((S.page 2).shape _ _ (no_incoming_two_zero _))

/-- With no outgoing transgression, the native target homology inclusion is an isomorphism. -/
def firstQuadrantD2TargetHomologyIso : (S.page 2).homology (0, 1) ≅ (S.page 2).opcycles (0, 1) :=
  (S.page 2).isoHomologyι (0, 1)
    ((ComplexShape.spectralSequenceNat (-2, 1)).next (0, 1)) rfl
    ((S.page 2).shape _ _ (no_outgoing_zero_one _))

/-- The kernel inclusion uses the native cycles inclusion and successor-page coordinate. -/
lemma firstQuadrantD2KernelInclusion_eq :
    firstQuadrantD2KernelInclusion S = (S.iso 2 3 (2, 0)).inv ≫
      (firstQuadrantD2SourceHomologyIso S).inv ≫ (S.page 2).iCycles (2, 0) := by
  let K := S.page 2
  let c := ComplexShape.spectralSequenceNat (-2, 1)
  have hnext : c.next (2, 0) = (0, 1) := c.next_eq' (by decide)
  let e := (K.cyclesIsKernel (2, 0) (0, 1) hnext).conePointUniqueUpToIso
    (kernelIsLimit (firstQuadrantD2 S))
  have he : e.hom ≫ kernel.ι (firstQuadrantD2 S) = K.iCycles (2, 0) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  simp only [firstQuadrantD2KernelInclusion, firstQuadrantD2KernelIso,
    firstQuadrantD2SourceHomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [he]

/-- The cokernel projection uses native opcycles and the successor-page coordinate. -/
lemma firstQuadrantD2CokernelProjection_eq :
    firstQuadrantD2CokernelProjection S = (S.page 2).pOpcycles (0, 1) ≫
      (firstQuadrantD2TargetHomologyIso S).inv ≫ (S.iso 2 3 (0, 1)).hom := by
  let K := S.page 2
  let c := ComplexShape.spectralSequenceNat (-2, 1)
  have hprev : c.prev (0, 1) = (2, 0) := c.prev_eq' (by decide)
  let e := (K.opcyclesIsCokernel (2, 0) (0, 1) hprev).coconePointUniqueUpToIso
    (cokernelIsColimit (firstQuadrantD2 S))
  have he : cokernel.π (firstQuadrantD2 S) ≫ e.inv = K.pOpcycles (0, 1) :=
    IsColimit.comp_coconePointUniqueUpToIso_inv _ _ WalkingParallelPair.one
  simp only [firstQuadrantD2CokernelProjection, firstQuadrantD2CokernelIso,
    firstQuadrantD2TargetHomologyIso, Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, he]
  simp only [Category.assoc]

variable {S} {T : SpectralSequence C (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 1}

private lemma sourceHomologyIso_inv_naturality (φ : S ⟶ T) :
    HomologicalComplex.homologyMap (φ.hom 2) (2, 0) ≫
        (firstQuadrantD2SourceHomologyIso T).inv =
      (firstQuadrantD2SourceHomologyIso S).inv ≫
        HomologicalComplex.cyclesMap (φ.hom 2) (2, 0) := by
  let eS := firstQuadrantD2SourceHomologyIso S
  let eT := firstQuadrantD2SourceHomologyIso T
  have h : eS.hom ≫ HomologicalComplex.homologyMap (φ.hom 2) (2, 0) =
      HomologicalComplex.cyclesMap (φ.hom 2) (2, 0) ≫ eT.hom :=
    HomologicalComplex.homologyπ_naturality (φ.hom 2) (2, 0)
  apply (cancel_epi eS.hom).1
  rw [← Category.assoc, h, Category.assoc, eT.hom_inv_id, Category.comp_id,
    ← Category.assoc, eS.hom_inv_id, Category.id_comp]

private lemma targetHomologyIso_inv_naturality (φ : S ⟶ T) :
    HomologicalComplex.opcyclesMap (φ.hom 2) (0, 1) ≫
        (firstQuadrantD2TargetHomologyIso T).inv =
      (firstQuadrantD2TargetHomologyIso S).inv ≫
        HomologicalComplex.homologyMap (φ.hom 2) (0, 1) := by
  let eS := firstQuadrantD2TargetHomologyIso S
  let eT := firstQuadrantD2TargetHomologyIso T
  have h : HomologicalComplex.homologyMap (φ.hom 2) (0, 1) ≫ eT.hom =
      eS.hom ≫ HomologicalComplex.opcyclesMap (φ.hom 2) (0, 1) :=
    HomologicalComplex.homologyι_naturality (φ.hom 2) (0, 1)
  apply (cancel_epi eS.hom).1
  rw [← Category.assoc, ← h, Category.assoc, eT.hom_inv_id, Category.comp_id,
    ← Category.assoc, eS.hom_inv_id, Category.id_comp]

private lemma successorIso_inv_naturality (φ : S ⟶ T) (pq : ℕ × ℕ) :
    (φ.hom 3).f pq ≫ (T.iso 2 3 pq).inv =
      (S.iso 2 3 pq).inv ≫ HomologicalComplex.homologyMap (φ.hom 2) pq := by
  have h := congrArg (fun a => (S.iso 2 3 pq).inv ≫ a ≫ (T.iso 2 3 pq).inv)
    (φ.comm 2 3 pq)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

/-- The page-three kernel inclusion preserves every native spectral-sequence map. -/
@[reassoc]
lemma firstQuadrantD2KernelInclusion_naturality (φ : S ⟶ T) :
    (φ.hom 3).f (2, 0) ≫ firstQuadrantD2KernelInclusion T =
      firstQuadrantD2KernelInclusion S ≫ (φ.hom 2).f (2, 0) := by
  simp only [firstQuadrantD2KernelInclusion_eq, Category.assoc]
  rw [← Category.assoc, successorIso_inv_naturality, Category.assoc,
    ← Category.assoc (HomologicalComplex.homologyMap (φ.hom 2) (2, 0)),
    sourceHomologyIso_inv_naturality, Category.assoc, HomologicalComplex.cyclesMap_i]
  simp only [Category.assoc]

/-- The page-three cokernel projection preserves every native spectral-sequence map. -/
@[reassoc]
lemma firstQuadrantD2CokernelProjection_naturality (φ : S ⟶ T) :
    (φ.hom 2).f (0, 1) ≫ firstQuadrantD2CokernelProjection T =
      firstQuadrantD2CokernelProjection S ≫ (φ.hom 3).f (0, 1) := by
  simp only [firstQuadrantD2CokernelProjection_eq, Category.assoc]
  rw [← HomologicalComplex.p_opcyclesMap_assoc,
    ← Category.assoc (HomologicalComplex.opcyclesMap (φ.hom 2) (0, 1)),
    targetHomologyIso_inv_naturality, Category.assoc, φ.comm]
  simp only [Category.assoc]

end CategoryTheory.SpectralSequence
