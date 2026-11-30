/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientUniversal
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Isomorphism theorems for Lie-module quotients

The native first isomorphism for modules is equivariant for a Lie coefficient map. The native
third isomorphism for modules is equivariant for nested Lie submodules. Both constructions keep
the original linear equivalence and quotient carriers; equivariance follows by checking actual
quotient representatives. No isomorphism or compatibility certificate is an input.
-/

@[expose] public section
noncomputable section

universe u v w w'

namespace LieModuleHom

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- The native first isomorphism identifies the Lie quotient by a kernel with the actual range. -/
def quotKerEquivRange (f : M →ₗ⁅R,L⁆ N) : (M ⧸ f.ker) ≃ₗ⁅R,L⁆ f.range := by
  let e := f.toLinearMap.quotKerEquivRange
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x q
        obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' f.ker q
        apply Subtype.ext
        change f ⁅x, m⁆ = ⁅x, f m⁆
        exact f.map_lie x m }

/-- The range equivalence sends an actual represented coefficient to its original image. -/
theorem quotKerEquivRange_mk (f : M →ₗ⁅R,L⁆ N) (m : M) :
    (quotKerEquivRange f (LieSubmodule.Quotient.mk' f.ker m) : N) = f m :=
  LinearMap.quotKerEquivRange_apply_mk f.toLinearMap m

/-- The Lie first isomorphism has exactly the original native linear equivalence. -/
theorem quotKerEquivRange_toLinearEquiv (f : M →ₗ⁅R,L⁆ N) :
    (quotKerEquivRange f).toLinearEquiv = f.toLinearMap.quotKerEquivRange := rfl

/-- A surjective equivariant coefficient map identifies its kernel quotient with its target. -/
def quotKerEquivOfSurjective (f : M →ₗ⁅R,L⁆ N) (hf : Function.Surjective f) :
    (M ⧸ f.ker) ≃ₗ⁅R,L⁆ N := by
  let e := f.toLinearMap.quotKerEquivOfSurjective hf
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x q
        obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' f.ker q
        change f ⁅x, m⁆ = ⁅x, f m⁆
        exact f.map_lie x m }

/-- The surjective Lie first isomorphism retains every actual coefficient value. -/
theorem quotKerEquivOfSurjective_mk (f : M →ₗ⁅R,L⁆ N)
    (hf : Function.Surjective f) (m : M) :
    quotKerEquivOfSurjective f hf (LieSubmodule.Quotient.mk' f.ker m) = f m :=
  LinearMap.quotKerEquivOfSurjective_apply_mk f.toLinearMap hf m

/-- The surjective Lie first isomorphism keeps the native linear comparison. -/
theorem quotKerEquivOfSurjective_toLinearEquiv (f : M →ₗ⁅R,L⁆ N)
    (hf : Function.Surjective f) :
    (quotKerEquivOfSurjective f hf).toLinearEquiv =
      f.toLinearMap.quotKerEquivOfSurjective hf := rfl

/-- The inverse range comparison carries an actual image back to its represented source class. -/
theorem quotKerEquivRange_symm_image (f : M →ₗ⁅R,L⁆ N) (m : M)
    (hm : f m ∈ f.range) :
    (quotKerEquivRange f).symm ⟨f m, hm⟩ = LieSubmodule.Quotient.mk' f.ker m :=
  LinearMap.quotKerEquivRange_symm_apply_image f.toLinearMap m hm

/-- The inverse surjective comparison returns the source class of every actual image. -/
theorem quotKerEquivOfSurjective_symm_image (f : M →ₗ⁅R,L⁆ N)
    (hf : Function.Surjective f) (m : M) :
    (quotKerEquivOfSurjective f hf).symm (f m) = LieSubmodule.Quotient.mk' f.ker m :=
  LinearMap.quotKerEquivOfSurjective_symm_apply f.toLinearMap hf m

end LieModuleHom

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- For nested Lie submodules, the native third isomorphism is a Lie-module equivalence. -/
def quotientQuotientEquivQuotient (S T : LieSubmodule R L M) (h : S ≤ T) :
    ((M ⧸ S) ⧸ T.map (Quotient.mk' S)) ≃ₗ⁅R,L⁆ M ⧸ T := by
  let e := Submodule.quotientQuotientEquivQuotient S.toSubmodule T.toSubmodule h
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x q
        obtain ⟨s, rfl⟩ := Quotient.surjective_mk' (T.map (Quotient.mk' S)) q
        obtain ⟨m, rfl⟩ := Quotient.surjective_mk' S s
        change Quotient.mk' T ⁅x, m⁆ = ⁅x, Quotient.mk' T m⁆
        exact (Quotient.mk' T).map_lie x m }

/-- The third isomorphism sends the class of the class of m to its class modulo T. -/
theorem quotientQuotientEquivQuotient_mk_mk (S T : LieSubmodule R L M)
    (h : S ≤ T) (m : M) :
    quotientQuotientEquivQuotient S T h
        (Quotient.mk' (T.map (Quotient.mk' S)) (Quotient.mk' S m)) =
      Quotient.mk' T m := rfl

/-- The Lie third isomorphism has exactly the native module third-isomorphism map. -/
theorem quotientQuotientEquivQuotient_toLinearEquiv (S T : LieSubmodule R L M)
    (h : S ≤ T) :
    (quotientQuotientEquivQuotient S T h).toLinearEquiv =
      Submodule.quotientQuotientEquivQuotient S.toSubmodule T.toSubmodule h := rfl

/-- The inverse third isomorphism retains a represented coefficient through both projections. -/
theorem quotientQuotientEquivQuotient_symm_mk (S T : LieSubmodule R L M)
    (h : S ≤ T) (m : M) :
    (quotientQuotientEquivQuotient S T h).symm (Quotient.mk' T m) =
      Quotient.mk' (T.map (Quotient.mk' S)) (Quotient.mk' S m) :=
  (quotientQuotientEquivQuotient S T h).symm_apply_eq.mpr
    (quotientQuotientEquivQuotient_mk_mk S T h m).symm

end LieSubmodule
