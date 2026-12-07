/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality

/-!
# General input maps of actual CE coefficient coinvariants

A Lie map and an equivariant linear coefficient map induce a map on
actual degree-zero CE coefficient homology through its universal
action-annihilating property. Both Lie-carrier and coefficient universes
may vary independently. The actual class representative characterizes
this map and proves its compatibility with native coefficient maps,
composition and the actual action-span quotient maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v v' v'' w w' w''

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {L'' : Type v''} [LieRing L''] [LieAlgebra R L'']
variable {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L'' P] [LieModule R L'' P]

/-- Actual equivariant CE input maps induce the universal map of native degree-zero homology. -/
def inputMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    (coefficientComplex R L M).homology 0 →ₗ[R] (coefficientComplex R L' N).homology 0 :=
  desc R L M _ ((classMap R L' N).comp g) (fun x m => by
    rw [LinearMap.comp_apply, h, classOf_lie])

/-- The actual input map sends each native coefficient class to its mapped coefficient class. -/
@[simp] theorem inputMap_classOf (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (m : M) :
    inputMap R f g h (classOf R L M m) = classOf R L' N (g m) :=
  desc_classOf R L M _ _ _ m

/-- Equivariant CE input maps preserve the actual coefficient action-span relation. -/
theorem input_actionSpan_le_comap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    actionSpan R L M ≤ (actionSpan R L' N).comap g := by
  apply Submodule.span_le.mpr
  rintro z ⟨⟨x, m⟩, rfl⟩
  change g ⁅x, m⁆ ∈ actionSpan R L' N
  rw [h]
  exact lie_mem_actionSpan R L' N (f x) (g m)

/-- The native quotient map on actual coinvariants of general equivariant CE inputs. -/
def inputCoinvariantsMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    Coinvariants R L M →ₗ[R] Coinvariants R L' N :=
  (actionSpan R L M).mapQ (actionSpan R L' N) g (input_actionSpan_le_comap R f g h)

/-- The actual equivariant input quotient map retains each mapped coefficient representative. -/
@[simp] theorem inputCoinvariantsMap_mkQ (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (m : M) :
    inputCoinvariantsMap R f g h ((actionSpan R L M).mkQ m) =
      (actionSpan R L' N).mkQ (g m) := rfl

/-- The native coinvariant equivalence respects general equivariant CE input maps across all universes. -/
theorem coinvariantsEquiv_input_naturality (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    (coinvariantsEquiv R L' N).toLinearMap.comp (inputMap R f g h) =
      (inputCoinvariantsMap R f g h).comp (coinvariantsEquiv R L M).toLinearMap := by
  apply homology_ext R L M (Coinvariants R L' N)
  intro m
  simp only [LinearMap.comp_apply, inputMap_classOf, coinvariantsEquiv_classOf,
    inputCoinvariantsMap_mkQ]

/-- Actual CE input maps compose according to their actual Lie and coefficient input maps. -/
theorem inputMap_comp (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (f' : L' →ₗ⁅R⁆ L'') (g' : N →ₗ[R] P)
    (h' : ∀ x n, g' ⁅x, n⁆ = ⁅f' x, g' n⁆) :
    (inputMap R f' g' h').comp (inputMap R f g h) =
      inputMap R (f'.comp f) (g'.comp g) (fun x m => by
        rw [LinearMap.comp_apply, h, h']; rfl) := by
  apply homology_ext R L M ((coefficientComplex R L'' P).homology 0)
  intro m
  simp only [LinearMap.comp_apply, inputMap_classOf]

section NativeCoefficientMaps

variable {L : Type v} [LieRing L] [LieAlgebra R L]
  {M N : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- For fixed Lie input, the universal input map is the actual native coefficient chain homology map. -/
theorem inputMap_eq_native (g : M →ₗ⁅R,L⁆ N) :
    inputMap R (LieHom.id : L →ₗ⁅R⁆ L) g.toLinearMap
        (fun x m => LieModuleHom.map_lie g x m) =
      (HomologicalComplex.homologyMap (coefficientComplexMap R L M g) 0).hom := by
  apply homology_ext R L M ((coefficientComplex R L N).homology 0)
  intro m
  simp only [inputMap_classOf, classOf_naturality]

end NativeCoefficientMaps

end ChevalleyEilenberg.CoefficientHomologyZero
