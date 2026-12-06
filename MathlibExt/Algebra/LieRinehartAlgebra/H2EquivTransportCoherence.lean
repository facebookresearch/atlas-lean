/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.H2EquivTransport

/-!
# Coherence of second Lie–Rinehart cohomology transport

The forward equivalence on second cohomology follows the order of the compatible
Lie and coefficient equivalences. The laws are equalities on the whole homology
module, since every class has a closed representative.
-/

public section

open LieRinehartCohomology

namespace LieRinehartAlgebra.Equiv

variable {R A₁ A₂ A₃ L₁ L₂ L₃ : Type*} [CommRing R]
  [CommRing A₁] [CommRing A₂] [CommRing A₃] [Algebra R A₁] [Algebra R A₂] [Algebra R A₃]
  [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
  [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]
  [LieRing L₃] [Module A₃ L₃] [LieRingModule L₃ A₃] [LieAlgebra R L₃]
  [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
  [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂]
  [LieRinehartRing A₃ L₃] [LieRinehartAlgebra R A₃ L₃]
  {σ : A₁ ≃ₐ[R] A₂} {τ : A₂ ≃ₐ[R] A₃}

/-- A compatible equivalence whose coefficient and Lie maps are identities
induces the identity equivalence on second cohomology. -/
lemma h2LinearEquiv_eq_refl
    (E : LieRinehartAlgebra.Equiv (AlgEquiv.refl : A₁ ≃ₐ[R] A₁) L₁ L₁)
    (hE : E.toLieEquiv = LieEquiv.refl) : E.h2LinearEquiv = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro c
  obtain ⟨ω, hω, rfl⟩ := exists_h2Class c
  rw [E.h2LinearEquiv_h2Class, LinearEquiv.refl_apply]
  congr 1
  apply twoCochain_ext
  intro x y
  have fix (z : L₁) : E z = z := congrArg (fun f : L₁ ≃ₗ⁅R⁆ L₁ ↦ f z) hE
  have invFix (z : L₁) : E.inverse z = z := by
    simpa only [fix] using E.inverse_apply_apply z
  rw [E.twoCochainLinearEquiv_apply, invFix, invFix]
  rfl

/-- If `G` has coefficient map `σ.trans τ` and Lie map `E.toLieEquiv.trans F.toLieEquiv`,
forward transport along `G` equals transport along `E` followed by transport along `F`. -/
lemma h2LinearEquiv_eq_trans (E : LieRinehartAlgebra.Equiv σ L₁ L₂)
    (F : LieRinehartAlgebra.Equiv τ L₂ L₃) (G : LieRinehartAlgebra.Equiv (σ.trans τ) L₁ L₃)
    (hG : G.toLieEquiv = E.toLieEquiv.trans F.toLieEquiv) :
    G.h2LinearEquiv = E.h2LinearEquiv.trans F.h2LinearEquiv := by
  apply LinearEquiv.ext
  intro c
  obtain ⟨ω, hω, rfl⟩ := exists_h2Class c
  rw [LinearEquiv.trans_apply, G.h2LinearEquiv_h2Class, E.h2LinearEquiv_h2Class,
    F.h2LinearEquiv_h2Class]
  congr 1
  apply twoCochain_ext
  intro x y
  obtain ⟨u, rfl⟩ := G.toLieEquiv.surjective x
  obtain ⟨v, rfl⟩ := G.toLieEquiv.surjective y
  have forward (z : L₁) : G z = F (E z) := congrArg (fun f : L₁ ≃ₗ⁅R⁆ L₃ ↦ f z) hG
  change G.twoCochainLinearEquiv ω ![G u, G v] =
    F.twoCochainLinearEquiv (E.twoCochainLinearEquiv ω) ![G u, G v]
  rw [G.twoCochainLinearEquiv_apply, G.inverse_apply_apply, G.inverse_apply_apply, forward, forward,
    F.twoCochainLinearEquiv_apply, F.inverse_apply_apply, F.inverse_apply_apply,
    E.twoCochainLinearEquiv_apply, E.inverse_apply_apply, E.inverse_apply_apply]
  rfl

/-- Transport along the inverse compatible equivalence is the inverse of forward
transport on the entire second cohomology module. -/
@[simp] lemma h2LinearEquiv_inverse (E : LieRinehartAlgebra.Equiv σ L₁ L₂) :
    E.inverse.h2LinearEquiv = E.h2LinearEquiv.symm := by
  apply LinearEquiv.ext
  intro c
  obtain ⟨η, hη, rfl⟩ := exists_h2Class c
  rw [E.inverse.h2LinearEquiv_h2Class, E.h2LinearEquiv_symm_h2Class]
  congr 1
  apply twoCochain_ext
  intro x y
  rw [twoCochainLinearEquiv_apply, twoCochainLinearEquiv_symm_apply,
    inverse_inverse_apply, inverse_inverse_apply]

end LieRinehartAlgebra.Equiv
