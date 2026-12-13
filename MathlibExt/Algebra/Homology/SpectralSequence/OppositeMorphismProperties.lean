/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeEquivalence
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Morphism properties of opposite full spectral sequences

The existing opposite and unop functors are equivalences: their actual
round-trip maps provide preimages and essential surjectivity. Consequently
opposite coefficient transport exchanges monicity and epicity of full
morphisms. The objectwise page family reflects these two properties and
detects invertibility; no converse preservation assertion for page Mono/Epi
is needed. Shapes, starting pages and object-index universes are arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v uκ

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type uκ} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The inverse double-opposite comparison is the identity on each page. -/
@[simp]
theorem unopOpIso_inv_hom_hom (X : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    (unopOpIso X).inv.hom r hr = 𝟙 (X.page r hr) := rfl

/-- The inverse opposite-unop comparison is the identity on each page. -/
@[simp]
theorem opUnopIso_inv_hom_hom (X : SpectralSequence Cᵒᵖ c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    (opUnopIso X).inv.hom r hr = 𝟙 (X.page r hr) := rfl

/-- Actual unop maps and the existing round trip lift every opposite full map. -/
instance opFunctor_full : (opFunctor (C := C) (c := c) (r₀ := r₀)).Full where
  map_surjective {X Y} f := by
    refine ⟨((unopOpIso (unop Y)).inv ≫ unopMap f ≫ (unopOpIso (unop X)).hom).op, ?_⟩
    apply hom_ext
    intro r hr
    apply HomologicalComplex.Hom.ext
    funext i
    simp only [opFunctor, Quiver.Hom.unop_op, opMap_hom_f, comp_hom,
      HomologicalComplex.comp_f, unopOpIso_inv_hom_hom, unopOpIso_hom_hom,
      HomologicalComplex.id_f, unopMap_hom_f, Category.id_comp, Category.comp_id,
      Quiver.Hom.op_unop]

/-- Actual op maps and the existing round trip lift every unop full map. -/
instance unopFunctor_full : (unopFunctor (C := C) (c := c) (r₀ := r₀)).Full where
  map_surjective {X Y} f := by
    refine ⟨((opUnopIso (unop Y)).inv ≫ opMap f ≫ (opUnopIso (unop X)).hom).op, ?_⟩
    apply hom_ext
    intro r hr
    apply HomologicalComplex.Hom.ext
    funext i
    simp only [unopFunctor, Quiver.Hom.unop_op, unopMap_hom_f, comp_hom,
      HomologicalComplex.comp_f, opUnopIso_inv_hom_hom, opUnopIso_hom_hom,
      HomologicalComplex.id_f, opMap_hom_f, Category.id_comp, Category.comp_id,
      Quiver.Hom.unop_op]

/-- An opposite coefficient sequence is in the image through its actual unop. -/
instance opFunctor_essSurj : (opFunctor (C := C) (c := c) (r₀ := r₀)).EssSurj where
  mem_essImage X := ⟨op X.unop, ⟨opUnopIso X⟩⟩

/-- A coefficient sequence is in the unop image through its actual opposite. -/
instance unopFunctor_essSurj : (unopFunctor (C := C) (c := c) (r₀ := r₀)).EssSurj where
  mem_essImage X := ⟨op X.op, ⟨unopOpIso X⟩⟩

/-- The existing opposite full-sequence functor is an equivalence. -/
instance opFunctor_isEquivalence :
    (opFunctor (C := C) (c := c) (r₀ := r₀)).IsEquivalence where

/-- The existing unop full-sequence functor is an equivalence. -/
instance unopFunctor_isEquivalence :
    (unopFunctor (C := C) (c := c) (r₀ := r₀)).IsEquivalence where

/-- Opposite coefficient transport turns an epic full map into a monic one,
and reflects this property. -/
theorem mono_opMap_iff {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    Mono (opMap φ) ↔ Epi φ := by
  let F := opFunctor (C := C) (c := c) (r₀ := r₀)
  letI : F.IsRightAdjoint := F.asEquivalence.symm.toAdjunction.isRightAdjoint
  simpa only [F, opFunctor, Quiver.Hom.unop_op, CategoryTheory.op_mono_iff] using
    F.mono_map_iff_mono φ.op

/-- Opposite coefficient transport turns a monic full map into an epic one,
and reflects this property. -/
theorem epi_opMap_iff {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    Epi (opMap φ) ↔ Mono φ := by
  let F := opFunctor (C := C) (c := c) (r₀ := r₀)
  letI : F.IsLeftAdjoint := F.asEquivalence.toAdjunction.isLeftAdjoint
  simpa only [F, opFunctor, Quiver.Hom.unop_op, CategoryTheory.op_epi_iff] using
    F.epi_map_iff_epi φ.op

/-- Unop coefficient transport exchanges epic and monic full maps. -/
theorem mono_unopMap_iff {X Y : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y) :
    Mono (unopMap φ) ↔ Epi φ := by
  let F := unopFunctor (C := C) (c := c) (r₀ := r₀)
  letI : F.IsRightAdjoint := F.asEquivalence.symm.toAdjunction.isRightAdjoint
  simpa only [F, unopFunctor, Quiver.Hom.unop_op, CategoryTheory.op_mono_iff] using
    F.mono_map_iff_mono φ.op

/-- Unop coefficient transport exchanges monic and epic full maps. -/
theorem epi_unopMap_iff {X Y : SpectralSequence Cᵒᵖ c r₀} (φ : X ⟶ Y) :
    Epi (unopMap φ) ↔ Mono φ := by
  let F := unopFunctor (C := C) (c := c) (r₀ := r₀)
  letI : F.IsLeftAdjoint := F.asEquivalence.toAdjunction.isLeftAdjoint
  simpa only [F, unopFunctor, Quiver.Hom.unop_op, CategoryTheory.op_epi_iff] using
    F.epi_map_iff_epi φ.op

/-- The actual double-opposite map preserves and reflects monicity. -/
theorem mono_unop_opMap_iff {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    Mono (unopMap (opMap φ)) ↔ Mono φ :=
  (mono_unopMap_iff (opMap φ)).trans (epi_opMap_iff φ)

/-- The actual double-opposite map preserves and reflects epicity. -/
theorem epi_unop_opMap_iff {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    Epi (unopMap (opMap φ)) ↔ Epi φ :=
  (epi_unopMap_iff (opMap φ)).trans (mono_opMap_iff φ)

/-- The actual double-opposite map preserves and reflects invertibility,
using the existing two single-opposite criteria. -/
theorem isIso_unop_opMap_iff {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    IsIso (unopMap (opMap φ)) ↔ IsIso φ :=
  (isIso_unopMap_iff (opMap φ)).trans (isIso_opMap_iff φ)

/-- The jointly faithful original page family reflects monicity. -/
theorem mono_of_mono_pages {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), Mono (φ.hom r hr)) : Mono φ where
  right_cancellation a b hab := by
    apply hom_ext
    intro r hr
    letI : Mono (φ.hom r hr) := hφ r hr
    apply (cancel_mono (φ.hom r hr)).1
    simpa only [comp_hom] using congrArg (fun f => f.hom r hr) hab

/-- The jointly faithful original page family reflects epicity. -/
theorem epi_of_epi_pages {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r), Epi (φ.hom r hr)) : Epi φ where
  left_cancellation a b hab := by
    apply hom_ext
    intro r hr
    letI : Epi (φ.hom r hr) := hφ r hr
    apply (cancel_epi (φ.hom r hr)).1
    simpa only [comp_hom] using congrArg (fun f => f.hom r hr) hab

/-- Monicity of every page-object map implies monicity of the full map,
using the existing native component criterion for chain maps. -/
theorem mono_of_mono_page_components {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r) (i : κ), Mono ((φ.hom r hr).f i)) : Mono φ :=
  mono_of_mono_pages φ (fun r hr => HomologicalComplex.mono_of_mono_f _ (hφ r hr))

/-- Epicity of every page-object map implies epicity of the full map,
without a converse preservation hypothesis on page evaluation. -/
theorem epi_of_epi_page_components {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y)
    (hφ : ∀ (r : ℤ) (hr : r₀ ≤ r) (i : κ), Epi ((φ.hom r hr).f i)) : Epi φ :=
  epi_of_epi_pages φ (fun r hr => HomologicalComplex.epi_of_epi_f _ (hφ r hr))

/-- The original objectwise page family detects invertibility of the full map. -/
theorem isIso_iff_isIso_page_components {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ (r : ℤ) (hr : r₀ ≤ r) (i : κ), IsIso ((φ.hom r hr).f i) := by
  constructor
  · intro h r hr i
    letI := h
    exact inferInstanceAs (IsIso
      (((pageFunctor C c r₀ r hr) ⋙ HomologicalComplex.eval C (c r) i).map φ))
  · intro h
    apply (isIso_iff_isIso_hom φ).mpr
    intro r hr
    letI : ∀ i, IsIso ((φ.hom r hr).f i) := h r hr
    exact HomologicalComplex.isIso_of_components (φ.hom r hr)

end CategoryTheory.SpectralSequence
