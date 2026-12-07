/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyCoinvariants

/-!
# Naturality of the actual CE coefficient coinvariant equivalence

Native Lie-module maps preserve the actual first differential and the
native class projection. Their action on native degree-zero homology is
therefore their action on coefficient representatives. The native
action-span quotient maps commute with the constructed coinvariant
equivalences. No flatness or projectivity hypothesis is used.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M N : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The native degree-zero coefficient equivalence respects actual Lie-module coefficient maps. -/
theorem zeroEquiv_naturality (f : M →ₗ⁅R,L⁆ N) :
    (zeroEquiv R L N).toLinearMap.comp ((coefficientComplexMap R L M f).f 0).hom =
      f.toLinearMap.comp (zeroEquiv R L M).toLinearMap := by
  apply TensorProduct.ext'
  intro a m
  change zeroEquiv R L N (a ⊗ₜ[R] f m) = f (zeroEquiv R L M (a ⊗ₜ[R] m))
  simp only [zeroEquiv, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    TensorProduct.lid_tmul, LieModuleHom.map_smul]

/-- The actual class projections commute with the native homology maps of Lie-module maps. -/
@[reassoc] theorem projection_naturality (f : M →ₗ⁅R,L⁆ N) :
    projection R L M ≫ HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0 =
      (coefficientComplexMap R L M f).f 0 ≫ projection R L N := by
  let C := coefficientComplex R L M
  letI : IsIso (C.iCycles 0) := C.isIso_iCycles 0 0 rfl (d_zero_zero R L M)
  apply (cancel_epi (C.iCycles 0)).mp
  rw [iCycles_projection_assoc, HomologicalComplex.homologyπ_naturality,
    ← HomologicalComplex.cyclesMap_i_assoc, iCycles_projection]

/-- Actual native homology maps of Lie-module maps act on coefficient class representatives. -/
@[simp] theorem classOf_naturality (f : M →ₗ⁅R,L⁆ N) (m : M) :
    HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0 (classOf R L M m) =
      classOf R L N (f m) := by
  have h := congrArg (fun g => g ((zeroEquiv R L M).symm m)) (projection_naturality R L f)
  have hf : (coefficientComplexMap R L M f).f 0 ((zeroEquiv R L M).symm m) =
      (zeroEquiv R L N).symm (f m) := by
    apply (zeroEquiv R L N).injective
    have h0 := LinearMap.congr_fun (zeroEquiv_naturality R L f) ((zeroEquiv R L M).symm m)
    simpa only [LinearMap.comp_apply, LinearEquiv.apply_symm_apply] using h0
  simpa only [classOf, classMap, LinearMap.comp_apply, hf] using h

/-- Actual Lie-module coefficient maps preserve the coefficient action-span relation. -/
theorem actionSpan_le_comap (f : M →ₗ⁅R,L⁆ N) :
    actionSpan R L M ≤ (actionSpan R L N).comap f.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro z ⟨⟨x, m⟩, rfl⟩
  change f ⁅x, m⁆ ∈ actionSpan R L N
  rw [LieModuleHom.map_lie]
  exact lie_mem_actionSpan R L N x (f m)

/-- The native coefficient coinvariant map induced by an actual Lie-module map. -/
def coinvariantsMap (f : M →ₗ⁅R,L⁆ N) : Coinvariants R L M →ₗ[R] Coinvariants R L N :=
  (actionSpan R L M).mapQ (actionSpan R L N) f.toLinearMap (actionSpan_le_comap R L f)

/-- The actual coinvariant map retains the mapped coefficient representative. -/
@[simp] theorem coinvariantsMap_mkQ (f : M →ₗ⁅R,L⁆ N) (m : M) :
    coinvariantsMap R L f ((actionSpan R L M).mkQ m) = (actionSpan R L N).mkQ (f m) := rfl

/-- The native CE homology coinvariant equivalence is natural in actual Lie-module maps. -/
theorem coinvariantsEquiv_naturality (f : M →ₗ⁅R,L⁆ N) :
    (coinvariantsEquiv R L N).toLinearMap.comp
        (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0).hom =
      (coinvariantsMap R L f).comp (coinvariantsEquiv R L M).toLinearMap := by
  apply homology_ext R L M (Coinvariants R L N)
  intro m
  simp only [LinearMap.comp_apply, classOf_naturality, coinvariantsEquiv_classOf,
    coinvariantsMap_mkQ]

/-- The universal action-annihilating descent is natural in actual Lie-module coefficient maps. -/
theorem desc_naturality {P : Type*} [AddCommGroup P] [Module R P]
    (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ[R] P) (hg : ∀ x n, g ⁅x, n⁆ = 0) :
    (desc R L N P g hg).comp
        (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0).hom =
      desc R L M P (g.comp f.toLinearMap) (fun x m => by
        rw [LinearMap.comp_apply, LieModuleHom.map_lie, hg]) := by
  apply homology_ext R L M P
  intro m
  simp only [LinearMap.comp_apply, classOf_naturality, desc_classOf]

end ChevalleyEilenberg.CoefficientHomologyZero
