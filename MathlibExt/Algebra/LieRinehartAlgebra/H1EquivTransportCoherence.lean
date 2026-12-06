/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.H1EquivTransport

/-!
# Coherence of Lie–Rinehart cohomology transport

Over a fixed base ring, first cohomology transport respects composition of compatible
Lie and coefficient equivalences in the forward direction. These are equalities on the
whole cohomology module: the native homology projection supplies a closed representative
for every class.
-/

public section

open CategoryTheory LieRinehartCohomology

namespace LieRinehartCohomology

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- Every element of the first cohomology module is the class of a closed one-cochain. -/
lemma exists_h1Class (c : lowDegreeH1 R (A := A) (L := L)) :
    ∃ (α : OneCochain A L) (h : d₁₂ R α = 0), h1Class α h = c := by
  let S := lowDegreeShortComplex R (A := A) (L := L)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance c
  let α : OneCochain A L := S.iCycles z
  have hα : d₁₂ R α = 0 :=
    congrArg (fun f : S.cycles ⟶ S.X₃ ↦ f z) S.iCycles_g
  have hcycle : ofClosed α hα = z := by
    apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
    exact iCycles_ofClosed α hα
  exact ⟨α, hα, by rw [h1Class, hcycle]; exact hz⟩

end LieRinehartCohomology

namespace LieRinehartAlgebra.Equiv

variable {R A₁ A₂ A₃ L₁ L₂ L₃ : Type*} [CommRing R]
  [CommRing A₁] [CommRing A₂] [CommRing A₃] [Algebra R A₁] [Algebra R A₂] [Algebra R A₃]
  [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
  [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]
  [LieRing L₃] [Module A₃ L₃] [LieRingModule L₃ A₃] [LieAlgebra R L₃]
  {σ : A₁ ≃ₐ[R] A₂} {τ : A₂ ≃ₐ[R] A₃}

/-- The identity Lie equivalence over the identity coefficient equivalence. -/
protected def refl : LieRinehartAlgebra.Equiv (AlgEquiv.refl : A₁ ≃ₐ[R] A₁) L₁ L₁ where
  toLieEquiv := LieEquiv.refl
  map_coeff_smul' _ _ := rfl
  map_anchor' _ _ := rfl

/-- Compose compatible equivalences, applying `E` before `F` and `σ` before `τ`. -/
protected def trans (E : LieRinehartAlgebra.Equiv σ L₁ L₂)
    (F : LieRinehartAlgebra.Equiv τ L₂ L₃) : LieRinehartAlgebra.Equiv (σ.trans τ) L₁ L₃ where
  toLieEquiv := E.toLieEquiv.trans F.toLieEquiv
  map_coeff_smul' a x := by
    change F (E (a • x)) = τ (σ a) • F (E x)
    rw [E.map_coeff_smul, F.map_coeff_smul]
  map_anchor' x a := by
    change τ (σ ⁅x, a⁆) = ⁅F (E x), τ (σ a)⁆
    rw [E.map_anchor, F.map_anchor]

/-- The identity compatible equivalence fixes every Lie input. -/
@[simp] lemma refl_apply (x : L₁) : (Equiv.refl (R := R) (A₁ := A₁)) x = x := by rfl

/-- The composite sends `x` to `F (E x)`. -/
@[simp] lemma trans_apply (E : LieRinehartAlgebra.Equiv σ L₁ L₂)
    (F : LieRinehartAlgebra.Equiv τ L₂ L₃) (x : L₁) : (E.trans F) x = F (E x) := by rfl

section Cohomology

variable [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
  [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂]
  [LieRinehartRing A₃ L₃] [LieRinehartAlgebra R A₃ L₃]

/-- Transport on first cohomology along the identity is the identity linear equivalence. -/
@[simp] lemma h1LinearEquiv_refl :
    (Equiv.refl (R := R) (A₁ := A₁) (L₁ := L₁)).h1LinearEquiv = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro c
  obtain ⟨α, hα, rfl⟩ := exists_h1Class c
  rw [h1LinearEquiv_h1Class, LinearEquiv.refl_apply]
  congr 1
  apply LinearMap.ext
  intro x
  have hx := (Equiv.refl (R := R) (A₁ := A₁) (L₁ := L₁)).inverse_apply_apply x
  rw [refl_apply] at hx
  rw [oneCochainLinearEquiv_apply, hx]
  rfl

/-- Forward transport along `E.trans F` applies transport along `E` and then along `F`. -/
lemma h1LinearEquiv_trans (E : LieRinehartAlgebra.Equiv σ L₁ L₂)
    (F : LieRinehartAlgebra.Equiv τ L₂ L₃) :
    (E.trans F).h1LinearEquiv = E.h1LinearEquiv.trans F.h1LinearEquiv := by
  apply LinearEquiv.ext
  intro c
  obtain ⟨α, hα, rfl⟩ := exists_h1Class c
  rw [LinearEquiv.trans_apply, h1LinearEquiv_h1Class, h1LinearEquiv_h1Class,
    h1LinearEquiv_h1Class]
  congr 1
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (E.trans F).toLieEquiv.surjective z
  change (E.trans F).oneCochainLinearEquiv α ((E.trans F) x) =
    F.oneCochainLinearEquiv (E.oneCochainLinearEquiv α) ((E.trans F) x)
  rw [oneCochainLinearEquiv_apply, inverse_apply_apply]
  rw [trans_apply, oneCochainLinearEquiv_apply, inverse_apply_apply,
    oneCochainLinearEquiv_apply, inverse_apply_apply]
  rfl

/-- Transport along the inverse compatible equivalence is inverse to forward transport on H¹. -/
@[simp] lemma h1LinearEquiv_inverse (E : LieRinehartAlgebra.Equiv σ L₁ L₂) :
    E.inverse.h1LinearEquiv = E.h1LinearEquiv.symm := by
  apply LinearEquiv.ext
  intro c
  obtain ⟨β, hβ, rfl⟩ := exists_h1Class c
  rw [h1LinearEquiv_h1Class, h1LinearEquiv_symm_h1Class]
  congr 1
  apply LinearMap.ext
  intro x
  rw [oneCochainLinearEquiv_apply, oneCochainLinearEquiv_symm_apply, inverse_inverse_apply]

end Cohomology

end LieRinehartAlgebra.Equiv
