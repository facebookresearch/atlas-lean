/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroCokernel

/-!
# The universal action-annihilating CE coefficient map

Every linear map from a Lie coefficient module which annihilates all
Lie action values descends uniquely to the actual native degree-zero CE
homology. The construction uses the native differential-range quotient,
so the target coefficient universe is independent of all input universes.
No flatness, projectivity or chosen output quotient is a hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w w'

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable (N : Type w') [AddCommGroup N] [Module R N]
local notation "C" => coefficientComplex R L M

/-- An action-annihilating coefficient map kills the actual native first boundary range. -/
theorem boundaryRange_le_ker (f : M →ₗ[R] N) (hf : ∀ x m, f ⁅x, m⁆ = 0) :
    boundaryRange R L M ≤ (f.comp (zeroEquiv R L M).toLinearMap).ker := by
  apply LinearMap.range_le_ker_iff.mpr
  rw [coefficientComplex_d_succ]
  apply TensorProduct.ext'
  intro a m
  have ha : a = HomologyOne.generator R L (exteriorPower.oneEquiv R L a) :=
    ((exteriorPower.oneEquiv R L).symm_apply_apply a).symm
  rw [ha]
  change f (zeroEquiv R L M
    (coefficientDifferential R L M 0
      (HomologyOne.generator R L (exteriorPower.oneEquiv R L a) ⊗ₜ[R] m))) = 0
  rw [differential_action, map_neg, hf, neg_zero]

/-- The actual universal descent of an action-annihilating map on arbitrary Lie coefficients. -/
def desc (f : M →ₗ[R] N) (hf : ∀ x m, f ⁅x, m⁆ = 0) : C.homology 0 →ₗ[R] N :=
  ((boundaryRange R L M).liftQ (f.comp (zeroEquiv R L M).toLinearMap)
    (boundaryRange_le_ker R L M N f hf)).comp (boundaryQuotientEquiv R L M).toLinearMap

/-- The descended map has the prescribed actual value on every coefficient class. -/
@[simp] theorem desc_classOf (f : M →ₗ[R] N) (hf : ∀ x m, f ⁅x, m⁆ = 0) (m : M) :
    desc R L M N f hf (classOf R L M m) = f m := by
  rw [desc, LinearMap.comp_apply, boundaryQuotientEquiv_classOf]
  have h := LinearMap.congr_fun
    ((boundaryRange R L M).liftQ_mkQ (f.comp (zeroEquiv R L M).toLinearMap)
      (boundaryRange_le_ker R L M N f hf)) ((zeroEquiv R L M).symm m)
  simpa only [LinearMap.comp_apply, LinearEquiv.apply_symm_apply] using h

/-- Native degree-zero CE homology maps are determined by their actual coefficient-class values. -/
theorem homology_ext (f g : C.homology 0 →ₗ[R] N)
    (h : ∀ m : M, f (classOf R L M m) = g (classOf R L M m)) : f = g := by
  ext z
  obtain ⟨m, rfl⟩ := classMap_surjective R L M z
  exact h m

/-- The universal descended map is unique on actual native degree-zero coefficient homology. -/
theorem desc_unique (f : M →ₗ[R] N) (hf : ∀ x m, f ⁅x, m⁆ = 0)
    (g : C.homology 0 →ₗ[R] N) (hg : ∀ m : M, g (classOf R L M m) = f m) :
    g = desc R L M N f hf := by
  apply homology_ext R L M N
  intro m
  rw [hg, desc_classOf]

/-- Postcomposition by an arbitrary linear map preserves the actual universal descent. -/
theorem desc_postcomp {P : Type*} [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (hf : ∀ x m, f ⁅x, m⁆ = 0) (g : N →ₗ[R] P) :
    g.comp (desc R L M N f hf) =
      desc R L M P (g.comp f) (fun x m => by rw [LinearMap.comp_apply, hf, map_zero]) := by
  apply homology_ext R L M P
  intro m
  simp only [LinearMap.comp_apply, desc_classOf]

end ChevalleyEilenberg.CoefficientHomologyZero
