/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFiniteCoefficientObjects
public import MathlibExt.CategoryTheory.Limits.Shapes.KernelCoefficientTransport

/-!
# **Naturality of the finite cycle-boundary short exact sequence**

The canonical sequence \(0\to B_k E\to Z_k E\to E_{r_0+k}\to0\) is functorial
in spectral-sequence morphisms. Exact coefficient transport identifies it with
the sequence for the mapped spectral sequence. Its comparison commutes with
arbitrary coefficient transformations, preserving all three original maps.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The finite cycle map preserves the identity morphism. -/
@[simp]
theorem nativeCyclesMap_id (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeCyclesMap (𝟙 E) pq k = 𝟙 _ := by
  apply (cancel_mono (nativeCycles E pq k).arrow).1
  simp only [nativeCyclesMap_arrow, id_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- Finite cycle maps preserve composition of spectral-sequence morphisms. -/
@[reassoc]
theorem nativeCyclesMap_comp {E E' E'' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (ψ : E' ⟶ E'') (pq : κ) (k : ℕ) :
    nativeCyclesMap (φ ≫ ψ) pq k = nativeCyclesMap φ pq k ≫ nativeCyclesMap ψ pq k := by
  apply (cancel_mono (nativeCycles E'' pq k).arrow).1
  simp only [Category.assoc, nativeCyclesMap_arrow, nativeCyclesMap_arrow_assoc,
    comp_hom, HomologicalComplex.comp_f]

/-- The finite boundary map preserves the identity morphism. -/
@[simp]
theorem nativeBoundariesMap_id (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundariesMap (𝟙 E) pq k = 𝟙 _ := by
  apply (cancel_mono (nativeBoundaries E pq k).arrow).1
  simp only [nativeBoundariesMap_arrow, id_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- Finite boundary maps preserve composition of spectral-sequence morphisms. -/
@[reassoc]
theorem nativeBoundariesMap_comp {E E' E'' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (ψ : E' ⟶ E'') (pq : κ) (k : ℕ) :
    nativeBoundariesMap (φ ≫ ψ) pq k =
      nativeBoundariesMap φ pq k ≫ nativeBoundariesMap ψ pq k := by
  apply (cancel_mono (nativeBoundaries E'' pq k).arrow).1
  simp only [Category.assoc, nativeBoundariesMap_arrow, nativeBoundariesMap_arrow_assoc,
    comp_hom, HomologicalComplex.comp_f]

/-- The finite cokernel map preserves the identity morphism. -/
@[simp]
theorem nativeStageQuotientMap_id (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeStageQuotientMap (𝟙 E) pq k = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (nativeBoundaryInclusion E pq k))).1
  simp only [nativeStageQuotientMap_π, nativeCyclesMap_id, Category.id_comp,
    Category.comp_id]

/-- The finite cokernel maps preserve composition. -/
@[reassoc]
theorem nativeStageQuotientMap_comp {E E' E'' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (ψ : E' ⟶ E'') (pq : κ) (k : ℕ) :
    nativeStageQuotientMap (φ ≫ ψ) pq k =
      nativeStageQuotientMap φ pq k ≫ nativeStageQuotientMap ψ pq k := by
  apply (cancel_epi (cokernel.π (nativeBoundaryInclusion E pq k))).1
  simp only [nativeStageQuotientMap_π, nativeStageQuotientMap_π_assoc,
    nativeCyclesMap_comp, Category.assoc]

/-- The finite boundary, cycle and page maps form the map of the original short exact row. -/
def nativeFinitePageKernelSequenceMap {E E' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (pq : κ) (k : ℕ) :
    nativeFinitePageKernelSequence E pq k ⟶ nativeFinitePageKernelSequence E' pq k :=
  ShortComplex.homMk (nativeBoundariesMap φ pq k) (nativeCyclesMap φ pq k)
    ((φ.hom (r₀ + (k : ℤ)) (by omega)).f pq)
    (nativeFiniteBoundarySquare φ pq k).symm
    (nativeFinitePageProjection_naturality φ pq k)

/-- The canonical short exact row map preserves identities. -/
@[simp]
theorem nativeFinitePageKernelSequenceMap_id
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeFinitePageKernelSequenceMap (𝟙 E) pq k = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · exact nativeBoundariesMap_id E pq k
  · exact nativeCyclesMap_id E pq k
  · change ((𝟙 E).hom (r₀ + (k : ℤ)) (by omega)).f pq = 𝟙 _
    simp only [id_hom, HomologicalComplex.id_f]

/-- The canonical short exact row maps preserve composition. -/
@[reassoc]
theorem nativeFinitePageKernelSequenceMap_comp {E E' E'' : SpectralSequence C c r₀}
    (φ : E ⟶ E') (ψ : E' ⟶ E'') (pq : κ) (k : ℕ) :
    nativeFinitePageKernelSequenceMap (φ ≫ ψ) pq k =
      nativeFinitePageKernelSequenceMap φ pq k ≫ nativeFinitePageKernelSequenceMap ψ pq k := by
  apply ShortComplex.hom_ext
  · exact nativeBoundariesMap_comp φ ψ pq k
  · exact nativeCyclesMap_comp φ ψ pq k
  · change ((φ ≫ ψ).hom (r₀ + (k : ℤ)) (by omega)).f pq = _
    simp only [comp_hom, HomologicalComplex.comp_f]

/-- The original finite short exact rows form a functor of spectral sequences. -/
def nativeFinitePageKernelSequenceFunctor (pq : κ) (k : ℕ) :
    SpectralSequence C c r₀ ⥤ ShortComplex C where
  obj E := nativeFinitePageKernelSequence E pq k
  map φ := nativeFinitePageKernelSequenceMap φ pq k
  map_id E := nativeFinitePageKernelSequenceMap_id E pq k
  map_comp φ ψ := nativeFinitePageKernelSequenceMap_comp φ ψ pq k

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Exact transport identifies the original finite short exact row with the mapped row. -/
def nativeTargetFinitePageKernelSequenceIso
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeFinitePageKernelSequence E pq k).map F ≅
      nativeFinitePageKernelSequence (F.mapSpectralSequence E) pq k :=
  ShortComplex.isoMk (nativeTargetBoundariesIso F E pq k)
    (nativeTargetCyclesIso F E pq k) (Iso.refl _)
    (nativeTargetBoundaryInclusion F E pq k).symm
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      (nativeTargetFinitePageProjection F E pq k).symm)

/-- The canonical row comparison is natural in the spectral-sequence morphism. -/
@[reassoc]
theorem nativeTargetFinitePageKernelSequenceIso_naturality
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) (k : ℕ) :
    F.mapShortComplex.map (nativeFinitePageKernelSequenceMap φ pq k) ≫
        (nativeTargetFinitePageKernelSequenceIso F E' pq k).hom =
      (nativeTargetFinitePageKernelSequenceIso F E pq k).hom ≫
        nativeFinitePageKernelSequenceMap (F.mapSpectralSequenceMap φ) pq k := by
  apply ShortComplex.hom_ext
  · exact nativeTargetBoundariesIso_naturality F φ pq k
  · exact nativeTargetCyclesIso_naturality F φ pq k
  · change F.map ((φ.hom (r₀ + (k : ℤ)) (by omega)).f pq) ≫ 𝟙 _ =
      𝟙 _ ≫ ((F.mapSpectralSequenceMap φ).hom (r₀ + (k : ℤ)) (by omega)).f pq
    simp only [Category.comp_id, Category.id_comp, Functor.mapSpectralSequenceMap_hom_f]

/-- The finite short exact row comparisons assemble into their natural isomorphism. -/
def nativeTargetFinitePageKernelSequenceNatIso
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (pq : κ) (k : ℕ) :
    nativeFinitePageKernelSequenceFunctor (C := C) (c := c) (r₀ := r₀) pq k ⋙
        F.mapShortComplex ≅
      F.mapSpectralSequenceFunctor ⋙
        nativeFinitePageKernelSequenceFunctor (C := D) (c := c) (r₀ := r₀) pq k :=
  NatIso.ofComponents (fun E => nativeTargetFinitePageKernelSequenceIso F E pq k)
    (fun φ => nativeTargetFinitePageKernelSequenceIso_naturality F φ pq k)

/-- A coefficient transformation preserves the whole canonical finite short exact row. -/
@[reassoc]
theorem nativeTargetFinitePageKernelSequenceIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeFinitePageKernelSequence E pq k).mapNatTrans τ ≫
        (nativeTargetFinitePageKernelSequenceIso G E pq k).hom =
      (nativeTargetFinitePageKernelSequenceIso F E pq k).hom ≫
        nativeFinitePageKernelSequenceMap (Functor.mapSpectralSequenceNatTrans τ E) pq k := by
  apply ShortComplex.hom_ext
  · exact nativeTargetBoundariesIso_coefficient τ E pq k
  · exact nativeTargetCyclesIso_coefficient τ E pq k
  · change τ.app ((E.page (r₀ + (k : ℤ)) (by omega)).X pq) ≫ 𝟙 _ =
      𝟙 _ ≫ ((Functor.mapSpectralSequenceNatTrans τ E).hom
        (r₀ + (k : ℤ)) (by omega)).f pq
    simp only [Category.comp_id, Category.id_comp,
      Functor.mapSpectralSequenceNatTrans_hom_f]

/-- The finite quotient comparison uses the same canonical page isomorphisms. -/
def nativeTargetStageQuotientIso
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    F.obj (nativeStageQuotient E pq k) ≅
      nativeStageQuotient (F.mapSpectralSequence E) pq k :=
  F.mapIso (nativeStageQuotientPageIso E pq k) ≪≫
    (nativeStageQuotientPageIso (F.mapSpectralSequence E) pq k).symm

/-- The quotient comparison retains the cokernel projection from the original cycles. -/
@[reassoc]
theorem nativeTargetStageQuotientIso_projection
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    F.map (cokernel.π (nativeBoundaryInclusion E pq k)) ≫
        (nativeTargetStageQuotientIso F E pq k).hom =
      (nativeTargetCyclesIso F E pq k).hom ≫
        cokernel.π (nativeBoundaryInclusion (F.mapSpectralSequence E) pq k) := by
  apply (cancel_mono (nativeStageQuotientPageIso (F.mapSpectralSequence E) pq k).hom).1
  simp only [nativeTargetStageQuotientIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.map_comp,
    nativeStageQuotientPageIso_π]
  exact nativeTargetFinitePageProjection F E pq k

/-- The finite cokernel comparison is natural under a coefficient transformation. -/
@[reassoc]
theorem nativeTargetStageQuotientIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeStageQuotient E pq k) ≫ (nativeTargetStageQuotientIso G E pq k).hom =
      (nativeTargetStageQuotientIso F E pq k).hom ≫
        nativeStageQuotientMap (Functor.mapSpectralSequenceNatTrans τ E) pq k := by
  apply (cancel_mono (nativeStageQuotientPageIso (G.mapSpectralSequence E) pq k).hom).1
  simp only [nativeTargetStageQuotientIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, nativeStageQuotientPageIso_naturality,
    Functor.mapSpectralSequenceNatTrans_hom_f, Iso.inv_hom_id_assoc]
  exact (τ.naturality (nativeStageQuotientPageIso E pq k).hom).symm

end CategoryTheory.SpectralSequence
