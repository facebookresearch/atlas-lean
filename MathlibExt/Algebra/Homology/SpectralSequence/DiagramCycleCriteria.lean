/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.PageCycleCriteria
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Cycle and boundary criteria for diagrams of successor pages

Let `A B : J ⥤ SpectralSequence C c r₀` be diagrams in an abelian category,
and let `φ : A ⟶ B` be a natural transformation. For `r₀ ≤ r`, the native
page-homology natural isomorphism compares the homology diagram at `r` with
the component diagram at `r + 1`.

The latter comparison is invertible precisely when, at every object of `J`,
the original source cycles and target boundaries cover target cycles and
the original target opcycle map and source outgoing map detect source
opcycles. Requiring these two conditions at every degree characterizes
invertibility of the whole successor-page diagram. The indexing category,
complex shapes and object and morphism universes are arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w uJ vJ

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]
  {A B : J ⥤ SpectralSequence C c r₀} (φ : A ⟶ B)
  (r : ℤ) (hr : r₀ ≤ r) (i : I)

local notation "Hᵣ" => pageFunctor C c r₀ r hr ⋙
  HomologicalComplex.homologyFunctor C (c r) i
local notation "X₊" => pageFunctor C c r₀ (r + 1) (by lia) ⋙
  HomologicalComplex.eval C (c (r + 1)) i
local notation "SC" j =>
  (HomologicalComplex.shortComplexFunctor C (c r) i).map ((φ.app j).hom r hr)

/-- The native page-homology comparison commutes with the original diagram
transformation through its actual homology and successor-component maps. -/
theorem pageHomologyNatIso_diagram_naturality :
    Functor.whiskerRight φ Hᵣ ≫
        (Functor.isoWhiskerLeft B (pageHomologyNatIso C c r₀ r (r + 1) i rfl hr)).hom =
      (Functor.isoWhiskerLeft A (pageHomologyNatIso C c r₀ r (r + 1) i rfl hr)).hom ≫
        Functor.whiskerRight φ X₊ := by
  apply NatTrans.ext
  funext j
  exact (pageHomologyNatIso C c r₀ r (r + 1) i rfl hr).hom.naturality (φ.app j)

/-- Invertibility of the successor-component diagram is equivalent to
coverage and detection at every original indexing object. -/
theorem isIso_successorComponentDiagram_iff_cycleBoundaryCover_and_opcycleDetection :
    IsIso (Functor.whiskerRight φ X₊) ↔
      (∀ j : J, Epi (ShortComplex.homologyCycleBoundaryCover (SC j))) ∧
        (∀ j : J, Mono (ShortComplex.homologyOpcycleDetection (SC j))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h
    constructor
    · intro j
      exact ((isIso_successor_f_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
        (φ.app j) r hr i).mp (h j)).1
    · intro j
      exact ((isIso_successor_f_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
        (φ.app j) r hr i).mp (h j)).2
  · rintro ⟨he, hm⟩ j
    exact (isIso_successor_f_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
      (φ.app j) r hr i).mpr ⟨he j, hm j⟩

/-- The original homology diagram has the same quantified coverage and
detection criterion, using its actual native homology maps. -/
theorem isIso_pageHomologyDiagram_iff_cycleBoundaryCover_and_opcycleDetection :
    IsIso (Functor.whiskerRight φ Hᵣ) ↔
      (∀ j : J, Epi (ShortComplex.homologyCycleBoundaryCover (SC j))) ∧
        (∀ j : J, Mono (ShortComplex.homologyOpcycleDetection (SC j))) := by
  have hpoint (j : J) :
      IsIso (HomologicalComplex.homologyMap ((φ.app j).hom r hr) i) ↔
        Epi (ShortComplex.homologyCycleBoundaryCover (SC j)) ∧
          Mono (ShortComplex.homologyOpcycleDetection (SC j)) :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap
      ((φ.app j).hom r hr) i).symm.trans
        (HomologicalComplex.quasiIsoAt_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
          ((φ.app j).hom r hr) i)
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h
    exact ⟨fun j => ((hpoint j).mp (h j)).1, fun j => ((hpoint j).mp (h j)).2⟩
  · rintro ⟨he, hm⟩ j
    exact (hpoint j).mpr ⟨he j, hm j⟩

/-- A whole successor-page diagram transformation is invertible precisely
when coverage and detection hold at every indexing object and every degree. -/
theorem isIso_successorPageDiagram_iff_cycleBoundaryCover_and_opcycleDetection :
    IsIso (Functor.whiskerRight φ (pageFunctor C c r₀ (r + 1) (by lia))) ↔
      ∀ (j : J) (k : I),
        Epi (ShortComplex.homologyCycleBoundaryCover
          ((HomologicalComplex.shortComplexFunctor C (c r) k).map
            ((φ.app j).hom r hr))) ∧
        Mono (ShortComplex.homologyOpcycleDetection
          ((HomologicalComplex.shortComplexFunctor C (c r) k).map
            ((φ.app j).hom r hr))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h j k
    letI : IsIso ((φ.app j).hom (r + 1) (by lia)) := h j
    exact (isIso_successor_f_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
      (φ.app j) r hr k).mp inferInstance
  · intro h j
    letI : ∀ k : I, IsIso (((φ.app j).hom (r + 1) (by lia)).f k) :=
      fun k => (isIso_successor_f_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
        (φ.app j) r hr k).mpr (h j k)
    exact HomologicalComplex.Hom.isIso_of_components _

end CategoryTheory.SpectralSequence
