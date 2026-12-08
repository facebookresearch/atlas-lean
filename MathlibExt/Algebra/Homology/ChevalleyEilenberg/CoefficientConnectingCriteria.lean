/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologySequence
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Kernel and image criteria for the actual CE connecting map

The exact CE coefficient sequence identifies the actual connecting
kernel and range. It follows that connecting is injective exactly
when the middle-to-quotient homology map is zero, and surjective
exactly when the first-to-middle homology map is zero. Together these
earn a native connecting isomorphism. These criteria allow the middle
homology objects themselves to be nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w

namespace ChevalleyEilenberg.CoefficientSequence

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M N Q : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]
variable (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ Q) (hfg : g.comp f = 0)
variable (hS : (sourceShortComplex R L f g hfg).ShortExact)
variable (hT : (∀ n, Module.Flat R (⋀[R]^n L)) ∨ Module.Flat R Q ∨
  Nonempty ((sourceShortComplex R L f g hfg).Splitting))

/-- Native connecting is injective precisely when the actual preceding coefficient homology map is zero. -/
theorem connecting_injective_iff (n : ℕ) :
    Function.Injective (connecting R L f g hfg hS hT n).hom ↔
      (HomologicalComplex.homologyMap (coefficientComplexMap R L N g) (n + 1)).hom = 0 := by
  rw [← LinearMap.ker_eq_bot, ← homologyMap_range_eq_connecting_ker,
    LinearMap.range_eq_bot]

/-- Native connecting is surjective precisely when the actual following coefficient homology map is zero. -/
theorem connecting_surjective_iff (n : ℕ) :
    Function.Surjective (connecting R L f g hfg hS hT n).hom ↔
      (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) n).hom = 0 := by
  rw [← LinearMap.range_eq_top, connecting_range_eq_ker, LinearMap.ker_eq_top]

/-- Actual vanishing of the neighboring coefficient homology maps characterizes the native connecting isomorphism. -/
theorem connecting_isIso_iff (n : ℕ) :
    IsIso (connecting R L f g hfg hS hT n) ↔
      (HomologicalComplex.homologyMap (coefficientComplexMap R L N g) (n + 1)).hom = 0 ∧
      (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) n).hom = 0 := by
  rw [ConcreteCategory.isIso_iff_bijective]
  change (Function.Injective (connecting R L f g hfg hS hT n).hom ∧
    Function.Surjective (connecting R L f g hfg hS hT n).hom) ↔ _
  rw [connecting_injective_iff, connecting_surjective_iff]

/-- Vanishing neighboring maps earn the actual native connecting isomorphism. -/
def connectingIso (n : ℕ)
    (hg : (HomologicalComplex.homologyMap (coefficientComplexMap R L N g) (n + 1)).hom = 0)
    (hf : (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) n).hom = 0) :
    (coefficientComplex R L Q).homology (n + 1) ≅ (coefficientComplex R L M).homology n := by
  letI : IsIso (connecting R L f g hfg hS hT n) :=
    (connecting_isIso_iff R L f g hfg hS hT n).mpr ⟨hg, hf⟩
  exact asIso (connecting R L f g hfg hS hT n)

/-- The first coefficient homology map is injective exactly when the preceding native connecting map vanishes. -/
theorem homologyMap_first_injective_iff (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) n).hom ↔
      (connecting R L f g hfg hS hT n).hom = 0 := by
  rw [← LinearMap.ker_eq_bot, ← connecting_range_eq_ker, LinearMap.range_eq_bot]

/-- The quotient coefficient homology map is surjective exactly when the following native connecting map vanishes. -/
theorem homologyMap_quotient_surjective_iff (n : ℕ) :
    Function.Surjective (HomologicalComplex.homologyMap (coefficientComplexMap R L N g) (n + 1)).hom ↔
      (connecting R L f g hfg hS hT n).hom = 0 := by
  rw [← LinearMap.range_eq_top, homologyMap_range_eq_connecting_ker, LinearMap.ker_eq_top]

end ChevalleyEilenberg.CoefficientSequence
