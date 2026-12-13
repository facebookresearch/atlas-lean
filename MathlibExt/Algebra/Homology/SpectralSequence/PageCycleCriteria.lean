/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Balanced
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyEpicCoverage
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyMonicDetection
public import MathlibExt.Algebra.Homology.SpectralSequence.PageQuasiIsoComparison

/-!
# Cycle and opcycle criteria for successor page components

An isomorphism on homology is characterized by two original maps of short
complexes. Source cycles together with target boundaries must cover the target
cycles, and source opcycles must be detected by their target images together
with the source map out of opcycles.

For a morphism of spectral sequences, the native page isomorphisms identify
this homology condition with invertibility of the successor page component.
The statements apply to any complex shape and any index in an abelian category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- At an index, a quasi-isomorphism is exactly joint coverage by source cycles
and target boundaries, together with detection of source opcycles by the
target opcycle map and the original source map out of opcycles. -/
theorem quasiIsoAt_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
    (f : K ⟶ L) (i : I) :
    QuasiIsoAt f i ↔
      Epi (ShortComplex.homologyCycleBoundaryCover
        ((shortComplexFunctor C c i).map f)) ∧
      Mono (ShortComplex.homologyOpcycleDetection
        ((shortComplexFunctor C c i).map f)) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, isIso_iff_mono_and_epi,
    mono_homologyMap_iff_mono_opcycleDetection,
    epi_homologyMap_iff_epi_cycleBoundaryCover]
  exact and_comm

end HomologicalComplex

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}
  {S T : SpectralSequence C c r₀}

/-- A successor page component is invertible exactly when the preceding page
map jointly covers target cycles modulo their original boundaries and detects
source opcycles using their target images and original outgoing boundary map.
The only page bound is the native condition `r₀ ≤ r`. -/
theorem isIso_successor_f_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
    (φ : S ⟶ T) (r : ℤ) (hr : r₀ ≤ r) (i : I) :
    IsIso ((φ.hom (r + 1)
      (le_trans hr (le_add_of_nonneg_right (show (0 : ℤ) ≤ 1 by decide)))).f i) ↔
      Epi (ShortComplex.homologyCycleBoundaryCover
        ((HomologicalComplex.shortComplexFunctor C (c r) i).map (φ.hom r hr))) ∧
      Mono (ShortComplex.homologyOpcycleDetection
        ((HomologicalComplex.shortComplexFunctor C (c r) i).map (φ.hom r hr))) :=
  (quasiIsoAt_hom_iff_isIso_successor_f φ r hr i).symm.trans
    (HomologicalComplex.quasiIsoAt_iff_epi_cycleBoundaryCover_and_mono_opcycleDetection
      (φ.hom r hr) i)

end CategoryTheory.SpectralSequence
