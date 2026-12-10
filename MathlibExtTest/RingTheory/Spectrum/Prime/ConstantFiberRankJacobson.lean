/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Spectrum.Prime.ConstantFiberRankJacobson
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.MvPolynomial

@[expose] public section

open DualNumber

/-- Consumer of the main statement, with its binders. -/
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsReduced R]
    [IsJacobsonRing R] [Module.Finite R M] (n : ℕ)
    (h : ∀ m : Ideal R, m.IsMaximal →
      Module.finrank (R ⧸ m) (M ⧸ m • (⊤ : Submodule R M)) = n) :
    Module.Projective R M :=
  Module.projective_of_isJacobsonRing_of_finrank_quotient_smul_top_constant n h

/-- Consumer of the statement over a field, with the source's hypotheses: an affine `k`-algebra
is a reduced finitely generated `k`-algebra. -/
example (k : Type*) {R M : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [IsReduced R] [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ)
    (h : ∀ m : Ideal R, m.IsMaximal →
      Module.finrank (R ⧸ m) (M ⧸ m • (⊤ : Submodule R M)) = n) :
    Module.Projective R M :=
  Algebra.FiniteType.projective_of_finrank_quotient_smul_top_constant k n h

/-- The conclusion feeds Mathlib's API: such a module is flat and finitely presented. -/
example (k : Type*) {M : Type*} [Field k] [AddCommGroup M]
    [Module (MvPolynomial (Fin 2) k) M] [Module.Finite (MvPolynomial (Fin 2) k) M] (n : ℕ)
    (h : ∀ m : Ideal (MvPolynomial (Fin 2) k), m.IsMaximal →
      Module.finrank (MvPolynomial (Fin 2) k ⧸ m)
        (M ⧸ m • (⊤ : Submodule (MvPolynomial (Fin 2) k) M)) = n) :
    Module.Flat (MvPolynomial (Fin 2) k) M ∧
      Module.FinitePresentation (MvPolynomial (Fin 2) k) M := by
  have := Algebra.FiniteType.projective_of_finrank_quotient_smul_top_constant k n h
  exact ⟨inferInstance, Module.finitePresentation_of_projective _ M⟩

-- Over a local ring `R`, the residue field `R ⧸ 𝔪` has a one-dimensional fibre at every
-- maximal ideal.
private theorem finrank_residue_quotient_smul_top {R : Type*} [CommRing R] [IsLocalRing R]
    (m : Ideal R) (hm : m.IsMaximal) :
    Module.finrank (R ⧸ m)
      ((R ⧸ IsLocalRing.maximalIdeal R) ⧸
        m • (⊤ : Submodule R (R ⧸ IsLocalRing.maximalIdeal R))) = 1 := by
  obtain rfl := IsLocalRing.eq_maximalIdeal hm
  set 𝔪 := IsLocalRing.maximalIdeal R
  let _ := Ideal.Quotient.field 𝔪
  have hbot : 𝔪 • (⊤ : Submodule R (R ⧸ 𝔪)) = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr x _ => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact 𝔪.mul_mem_right _ hr
  have hv : (Submodule.Quotient.mk (1 : R ⧸ 𝔪) : (R ⧸ 𝔪) ⧸ 𝔪 • (⊤ : Submodule R (R ⧸ 𝔪))) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, hbot, Submodule.mem_bot]
    exact one_ne_zero
  refine (finrank_eq_one_iff_of_ne_zero' _ hv).mpr fun w => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk 𝔪 y, ?_⟩
  rw [Module.Quotient.mk_smul_mk, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]

/-- Reducedness cannot be dropped. The dual numbers `ℚ[ε]` form a Jacobson ring that is not
reduced, as `ε * ε = 0`. Their residue field `ℚ[ε] ⧸ (ε)` is a finite module whose fibre has
dimension `1` at the only maximal ideal, but it is not projective. -/
example : IsJacobsonRing ℚ[ε] ∧
    Module.Finite ℚ[ε] (ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε]) ∧
    (∀ m : Ideal ℚ[ε], m.IsMaximal →
      Module.finrank (ℚ[ε] ⧸ m) ((ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε]) ⧸
        m • (⊤ : Submodule ℚ[ε] (ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε]))) = 1) ∧
    ¬ Module.Projective ℚ[ε] (ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε]) := by
  have : Module.Finite ℚ ℚ[ε] := Module.Finite.prod
  refine ⟨isJacobsonRing_of_finiteType (A := ℚ), inferInstance,
    fun m hm => finrank_residue_quotient_smul_top m hm, fun hP => ?_⟩
  have heps0 : (ε : ℚ[ε]) ≠ 0 := fun h => by
    simpa using congrArg TrivSqZeroExt.snd h
  have heps : (ε : ℚ[ε]) ∈ IsLocalRing.maximalIdeal ℚ[ε] := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    apply heps0
    simpa using hu.mul_left_cancel (eps_mul_eps.trans (mul_zero ε).symm)
  have := Module.free_of_flat_of_isLocalRing (R := ℚ[ε])
    (P := ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε])
  have hfaith := Module.Free.instFaithfulSMulOfNontrivial ℚ[ε]
    (ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε])
  apply heps0
  refine FaithfulSMul.eq_of_smul_eq_smul (α := ℚ[ε] ⧸ IsLocalRing.maximalIdeal ℚ[ε]) fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [zero_smul]
  change Ideal.Quotient.mk _ (ε * y) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (IsLocalRing.maximalIdeal ℚ[ε]).mul_mem_right _ heps
