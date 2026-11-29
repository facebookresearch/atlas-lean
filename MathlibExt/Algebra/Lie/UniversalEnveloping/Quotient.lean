/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.Submodule
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Lie.Quotient

/-!
# Lie quotients as actual enveloping-module quotients

The native Lie quotient projection is an equivariant surjection. Interpreting it over the
extended enveloping action preserves its kernel, so the native first-isomorphism theorem
identifies the enveloping-module quotient with the original Lie quotient. This equivalence
retains every represented coefficient and derives operator compatibility rather than assuming
an output isomorphism. The ring, Lie and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section

universe u v w w'

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The actual Lie quotient projection is enveloping-linear and surjective. -/
def envelopingQuotientMap (S : LieSubmodule R L M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    M →ₗ[UniversalEnvelopingAlgebra R L] M ⧸ S :=
  LieModuleHom.toUniversalEnvelopingLinearMap (LieSubmodule.Quotient.mk' S)

/-- Its kernel is the genuine transported Lie submodule. -/
theorem envelopingQuotientMap_ker (S : LieSubmodule R L M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    (envelopingQuotientMap S).ker = toEnvelopingSubmodule S := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  apply SetLike.ext
  intro m
  exact LieSubmodule.Quotient.mk_eq_zero S

/-- Native first isomorphism identifies the enveloping quotient with the original Lie quotient. -/
def envelopingQuotientEquiv (S : LieSubmodule R L M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    (M ⧸ toEnvelopingSubmodule S) ≃ₗ[UniversalEnvelopingAlgebra R L] M ⧸ S := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  let f := envelopingQuotientMap S
  have hf : Function.Surjective f := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ m => exact ⟨m, rfl⟩
  exact (Submodule.quotEquivOfEq (toEnvelopingSubmodule S) f.ker
    (envelopingQuotientMap_ker S).symm).trans (f.quotKerEquivOfSurjective hf)

/-- The quotient equivalence retains every represented coefficient value. -/
theorem envelopingQuotientEquiv_mk (S : LieSubmodule R L M) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    envelopingQuotientEquiv S (Submodule.Quotient.mk m) = LieSubmodule.Quotient.mk' S m := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  rw [envelopingQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- Scalar operators descend through the actual Lie quotient projection. -/
theorem envelopingQuotientMap_action (S : LieSubmodule R L M)
    (a : UniversalEnvelopingAlgebra R L) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
    envelopingQuotientMap S (a • m) = a • envelopingQuotientMap S m := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L (M ⧸ S)
  exact (envelopingQuotientMap S).map_smul a m

section Naturality

variable {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Quotient coefficient maps retain their actual values under enveloping quotient transport. -/
theorem envelopingQuotientEquiv_map_mk
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (hST : S ≤ T.comap f) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    letI := LieModule.universalEnvelopingModule R L (N ⧸ T)
    let hU : toEnvelopingSubmodule S ≤
        (toEnvelopingSubmodule T).comap (LieModuleHom.toUniversalEnvelopingLinearMap f) := by
      have h0 : toEnvelopingSubmodule S ≤ toEnvelopingSubmodule (T.comap f) :=
        (envelopingOrderIso (R := R) (L := L) (M := M)).monotone hST
      exact (toEnvelopingSubmodule_comap f T) ▸ h0
    envelopingQuotientEquiv T
        (Submodule.mapQ (toEnvelopingSubmodule S) (toEnvelopingSubmodule T)
          (LieModuleHom.toUniversalEnvelopingLinearMap f) hU (Submodule.Quotient.mk m)) =
      LieSubmodule.Quotient.mk' T (f m) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  letI := LieModule.universalEnvelopingModule R L (N ⧸ T)
  change envelopingQuotientEquiv T (Submodule.Quotient.mk (f m)) =
    LieSubmodule.Quotient.mk' T (f m)
  exact envelopingQuotientEquiv_mk T (f m)

end Naturality

end LieSubmodule
