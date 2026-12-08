/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyOneAbelianization

/-!
# Naturality of native first CE homology as Lie abelianization

Actual Lie maps preserve the native derived coefficient submodules.
Their native quotient maps commute with the constructed first-homology
abelianization equivalences. The universal bracket-annihilating descent
therefore identifies native first CE homology maps with the actual
coefficient maps on Lie algebra abelianization.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ChevalleyEilenberg.HomologyOne

variable (R : Type u) [CommRing R]
variable {L L' : Type v} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- Actual Lie maps preserve the native first derived coefficient submodule. -/
theorem derivedSubmodule_le_comap (f : L →ₗ⁅R⁆ L') :
    derivedSubmodule R L ≤ (derivedSubmodule R L').comap f.toLinearMap := by
  rw [derivedSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  apply Submodule.span_le.mpr
  rintro z ⟨x, y, rfl⟩
  change f ⁅x, y⁆ ∈ derivedSubmodule R L'
  rw [LieHom.map_lie]
  exact lie_mem_derivedSubmodule R L' (f x) (f y)

/-- The actual native coefficient quotient map on Lie algebra abelianizations. -/
def abelianizationMap (f : L →ₗ⁅R⁆ L') : Abelianization R L →ₗ[R] Abelianization R L' :=
  (derivedSubmodule R L).mapQ (derivedSubmodule R L') f.toLinearMap
    (derivedSubmodule_le_comap R f)

/-- The actual quotient map retains the mapped Lie representative. -/
@[simp] theorem abelianizationMap_mkQ (f : L →ₗ⁅R⁆ L') (x : L) :
    abelianizationMap R f ((derivedSubmodule R L).mkQ x) =
      (derivedSubmodule R L').mkQ (f x) := rfl

/-- The actual native first-homology equivalence with Lie abelianization is natural in Lie maps. -/
theorem abelianizationEquiv_naturality (f : L →ₗ⁅R⁆ L') :
    (abelianizationEquiv R L').toLinearMap.comp
        (HomologicalComplex.homologyMap (nativeComplexMap R L f) 1).hom =
      (abelianizationMap R f).comp (abelianizationEquiv R L).toLinearMap := by
  ext z
  obtain ⟨x, rfl⟩ := classMap_surjective R L z
  change abelianizationEquiv R L'
      (HomologicalComplex.homologyMap (nativeComplexMap R L f) 1 (classOf R L x)) = _
  rw [classOf_naturality]
  change toAbelianization R L' (classOf R L' (f x)) =
    abelianizationMap R f (toAbelianization R L (classOf R L x))
  rw [toAbelianization_classOf, toAbelianization_classOf, abelianizationMap_mkQ]

/-- The actual quotient-to-first-homology map is natural on Lie representatives and their quotients. -/
theorem fromAbelianization_naturality (f : L →ₗ⁅R⁆ L') :
    (HomologicalComplex.homologyMap (nativeComplexMap R L f) 1).hom.comp
        (fromAbelianization R L) =
      (fromAbelianization R L').comp (abelianizationMap R f) := by
  ext z
  obtain ⟨x, rfl⟩ := (derivedSubmodule R L).mkQ_surjective z
  simp only [LinearMap.comp_apply, fromAbelianization_mkQ, classOf_naturality,
    abelianizationMap_mkQ]

/-- Surjective actual Lie maps induce surjective native first CE homology maps. -/
theorem homologyOneMap_surjective (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) :
    Function.Surjective (HomologicalComplex.homologyMap (nativeComplexMap R L f) 1) := by
  intro z
  obtain ⟨y, rfl⟩ := classMap_surjective R L' z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨classOf R L x, classOf_naturality R f x⟩

end ChevalleyEilenberg.HomologyOne
