/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatPolynomialIntersections

/-!
# The two polynomial components of a localized variable

The integer component is zero and the localized component has linear coefficient one.
A tensor over the constants cannot have the latter coefficient. At the fourth-modulus
stage the same element is the image of a tensor with first coefficient zero and second
coefficient `1/4`.
-/

open scoped TensorProduct
open Polynomial Subalgebra

noncomputable section

namespace FaithfullyFlatPolynomialIntersectionsTests

private abbrev L := Localization.Away (2 : ℤ)
private abbrev B := ℤ × L
private abbrev A := Polynomial ℤ

attribute [local instance 1100] Prod.algebra Algebra.toModule

private abbrev marker : B ⊗[ℤ] A := ((0, 1) : B) ⊗ₜ[ℤ] (X : A)

private def read {F : Type*} [CommRing F] [Algebra ℤ F] (f : B →ₐ[ℤ] F) :
    B ⊗[ℤ] A →ₗ[ℤ] F :=
  (TensorProduct.rid ℤ F).toLinearMap.comp (TensorProduct.map f.toLinearMap (lcoeff ℤ 1))

private theorem read_coeff {F : Type*} [CommRing F] [Algebra ℤ F] (f : B →ₐ[ℤ] F)
    (b : B) (p : A) : read f (b ⊗ₜ[ℤ] p) = algebraMap ℤ F (p.coeff 1) * f b := by
  simp only [read, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.rid_tmul, lcoeff_apply, AlgHom.toLinearMap_apply, Algebra.smul_def]

private abbrev first := AlgHom.fst ℤ ℤ L
private abbrev second := AlgHom.snd ℤ ℤ L

/-- Only the localized component has a nonzero linear coefficient. -/
example : read first marker = 0 ∧ read second marker = 1 ∧ read second marker ≠ 0 := by
  simp only [marker, read_coeff, coeff_X_one, map_one, one_mul,
    AlgHom.fst_apply, AlgHom.snd_apply]
  let : IsDomain L := Localization.Away.isDomain (by decide : (2 : ℤ) ≠ 0)
  exact ⟨True.intro, True.intro, one_ne_zero⟩

private def fourth : L := IsLocalization.mk' L 1
  (⟨(4 : ℤ), ⟨2, rfl⟩⟩ : Submonoid.powers (2 : ℤ))

private def fourX : powTwoPolynomialConstants 2 := ⟨C 4 * X, by
  change ((C 4 * X : A).map (Int.castRingHom (ZMod 4))) ∈
    (Polynomial.CAlgHom (R := ℤ) (A := ZMod 4)).range
  rw [Polynomial.map_mul, map_C, show Int.castRingHom (ZMod 4) 4 = 0 by decide, C_0, zero_mul]
  exact zero_mem _⟩

/-- A specified fraction tensor maps to the localized variable at the fourth-modulus stage. -/
example : marker ∈ (powTwoPolynomialConstants 2).baseChange B := by
  refine ⟨((0, fourth) : B) ⊗ₜ[ℤ] fourX, ?_⟩
  change ((0, fourth) : B) ⊗ₜ[ℤ] (algebraMap ℤ A 4 * X) = marker
  have balance {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
      [Algebra R S] [Algebra R T] (r : R) (s : S) (t : T) :
      s ⊗ₜ[R] (algebraMap R T r * t) = (algebraMap R S r * s) ⊗ₜ[R] t := by
    rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def]
  have h : algebraMap ℤ B 4 * ((0, fourth) : B) = (0, 1) := by
    apply Prod.ext
    · change (4 : ℤ) * 0 = 0
      exact mul_zero _
    · change algebraMap ℤ L 4 * fourth = 1
      exact (IsLocalization.mk'_spec' (M := Submonoid.powers (2 : ℤ)) L 1
        ⟨4, ⟨2, rfl⟩⟩).trans (map_one _)
  exact (balance (R := ℤ) 4 ((0, fourth) : B) (X : A)).trans
    (congrArg (fun b : B ↦ b ⊗ₜ[ℤ] (X : A)) h)

/-- A nonzero linear coefficient excludes the localized variable from the extension of the
constant subalgebra. -/
example : marker ∉ (⊥ : Subalgebra ℤ A).baseChange B := by
  rintro ⟨z, hz⟩
  let g := Algebra.TensorProduct.map (AlgHom.id B B) (⊥ : Subalgebra ℤ A).val
  have hzero (w : B ⊗[ℤ] ↥(⊥ : Subalgebra ℤ A)) : read second (g w) = 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul b p =>
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp p.property
      change read second (b ⊗ₜ[ℤ] p.val) = 0
      change C c = p.val at hc
      rw [read_coeff, ← hc, coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), map_zero, zero_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have he := hzero z
  change g z = marker at hz
  rw [hz, read_coeff, coeff_X_one, map_one, one_mul] at he
  let : IsDomain L := Localization.Away.isDomain (by decide : (2 : ℤ) ≠ 0)
  exact one_ne_zero he

example : marker ∉ (⨅ n : ℕ, powTwoPolynomialConstants n).baseChange B :=
  faithfullyFlat_polynomial_baseChange_iInf_counterexample.2.2

end FaithfullyFlatPolynomialIntersectionsTests
