/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.PolynomialCongruenceBaseChange

/-!
# Distinct polynomial components at modulus four

The integral polynomial `4X` and the localized polynomial `X²/2` occur together in the
native image. By contrast, a tensor with integral component `X` is outside that image.
-/

open Polynomial Subalgebra
open scoped TensorProduct

noncomputable section

namespace PolynomialCongruenceBaseChangeTests

attribute [local instance 1100] Prod.algebra Algebra.toModule

private abbrev L := Localization.Away (2 : ℤ)
private abbrev B := ℤ × L
private abbrev A := Polynomial ℤ
private abbrev P := powTwoPolynomialConstants 2
private abbrev incl := Algebra.TensorProduct.map (AlgHom.id B B) P.val
private abbrev split := splitLocalizedPolynomial

private def denominator (k : ℕ) : Submonoid.powers (2 : ℤ) := ⟨(2 : ℤ) ^ k, ⟨k, rfl⟩⟩
private def fraction (k : ℕ) : L := IsLocalization.mk' L 1 (denominator k)
private abbrev half := fraction 1
private abbrev eighth := fraction 3

private theorem half_spec : algebraMap ℤ L 2 * half = 1 :=
  (IsLocalization.mk'_spec' L 1 (denominator 1)).trans (map_one _)

private theorem four_eighth : algebraMap ℤ L 4 * eighth = half := by
  apply (IsUnit.mul_left_inj (IsLocalization.map_units L (denominator 1))).mp
  change (algebraMap ℤ L 4 * eighth) * algebraMap ℤ L 2 = half * algebraMap ℤ L 2
  rw [mul_comm (algebraMap ℤ L 4 * eighth), mul_comm half,
    ← mul_assoc, ← map_mul, half_spec]
  exact (IsLocalization.mk'_spec' L 1 (denominator 3)).trans (map_one _)

private def integralTerm (k : ℕ) : P := ⟨C 4 * X ^ k, by
  change ((C 4 * X ^ k : A).map (Int.castRingHom (ZMod 4))) ∈
    (Polynomial.CAlgHom (R := ℤ) (A := ZMod 4)).range
  rw [Polynomial.map_mul, map_C, show Int.castRingHom (ZMod 4) 4 = 0 by decide, C_0, zero_mul]
  exact zero_mem _⟩

private def supplied : B ⊗[ℤ] P :=
  ((1, 0) : B) ⊗ₜ[ℤ] integralTerm 1 + ((0, eighth) : B) ⊗ₜ[ℤ] integralTerm 2

private theorem left_term : split (incl (((1, 0) : B) ⊗ₜ[ℤ] integralTerm 1)) =
    (C 4 * X, 0) := by
  simp only [incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change (TensorProduct.lid ℤ A ((1 : ℤ) ⊗ₜ[ℤ] (C 4 * X ^ 1)),
    (AddMonoidAlgebra.scalarTensorEquiv ℤ L : L ⊗[ℤ] A ≃ₐ[L] Polynomial L)
      ((0 : L) ⊗ₜ[ℤ] (C 4 * X ^ 1))) = _
  rw [TensorProduct.lid_tmul, one_smul, pow_one, TensorProduct.zero_tmul, map_zero]

private theorem right_term : split (incl (((0, eighth) : B) ⊗ₜ[ℤ] integralTerm 2)) =
    (0, monomial 2 half) := by
  simp only [incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change (TensorProduct.lid ℤ A ((0 : ℤ) ⊗ₜ[ℤ] (C 4 * X ^ 2)),
    (AddMonoidAlgebra.scalarTensorEquiv ℤ L : L ⊗[ℤ] A ≃ₐ[L] Polynomial L)
      (eighth ⊗ₜ[ℤ] (algebraMap ℤ A 4 * X ^ 2))) = _
  apply Prod.ext
  · rw [TensorProduct.zero_tmul, map_zero]
  · have balance {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
        [Algebra R S] [Algebra R T] (r : R) (s : S) (t : T) :
        s ⊗ₜ[R] (algebraMap R T r * t) = (algebraMap R S r * s) ⊗ₜ[R] t := by
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def]
    let e : L ⊗[ℤ] A ≃ₐ[L] Polynomial L := AddMonoidAlgebra.scalarTensorEquiv ℤ L
    change e (eighth ⊗ₜ[ℤ] (algebraMap ℤ A 4 * X ^ 2)) = monomial 2 half
    have h := congrArg e ((balance (R := ℤ) 4 eighth (X ^ 2 : A)).trans
      (congrArg (fun c : L ↦ c ⊗ₜ[ℤ] (X ^ 2 : A)) four_eighth))
    refine h.trans (e.eq_symm_apply.mp ?_)
    rw [X_pow_eq_monomial]
    exact (AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := ℤ) 2 half).symm

private theorem supplied_split : split (incl supplied) = (C 4 * X, monomial 2 half) := by
  rw [supplied, map_add, map_add, left_term, right_term]
  exact Prod.ext (add_zero _) (zero_add _)

example : ((split (incl supplied)).1).coeff 1 = 4 ∧
    ((split (incl supplied)).2).coeff 2 = half ∧ half ≠ 0 ∧
      half ∉ Set.range (algebraMap ℤ L) := by
  rw [supplied_split]
  let : IsDomain L := Localization.Away.isDomain (by decide : (2 : ℤ) ≠ 0)
  refine ⟨by simp, coeff_monomial_same 2 half, ?_, ?_⟩
  · intro hz
    exact one_ne_zero (by simpa only [hz, mul_zero] using half_spec.symm)
  · rintro ⟨r, hr⟩
    have hcast : algebraMap ℤ L (2 * r) = algebraMap ℤ L 1 := by
      rw [map_mul, hr, half_spec, map_one]
    have hinj := IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show (2 : ℤ) ≠ 0 by decide))
    have he := hinj hcast
    omega

private abbrev excluded : B ⊗[ℤ] A := ((1, 0) : B) ⊗ₜ[ℤ] (X : A)

example : excluded ∉ P.baseChange B := by
  rintro ⟨z, hz⟩
  have annihilates (w : B ⊗[ℤ] P) :
      (((split (incl w)).1).coeff 1 : ZMod 4) = 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul b p =>
      obtain ⟨c, hc⟩ := p.property
      have he := congrArg (fun v : Polynomial (ZMod 4) ↦ v.coeff 1) hc
      change (C c).coeff 1 = (p.val.map (Int.castRingHom (ZMod 4))).coeff 1 at he
      rw [coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), coeff_map] at he
      change 0 = ((p.val.coeff 1 : ℤ) : ZMod 4) at he
      change ((TensorProduct.lid ℤ A (b.1 ⊗ₜ[ℤ] p.val)).coeff 1 : ZMod 4) = 0
      rw [TensorProduct.lid_tmul, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul,
        Int.cast_mul, ← he, mul_zero]
    | add x y hx hy =>
      rw [map_add, map_add]
      change ((((split (incl x)).1 + (split (incl y)).1).coeff 1 : ℤ) : ZMod 4) = 0
      rw [coeff_add, Int.cast_add, hx, hy, add_zero]
  have bad := annihilates z
  change incl z = excluded at hz
  rw [hz] at bad
  change ((TensorProduct.lid ℤ A ((1 : ℤ) ⊗ₜ[ℤ] (X : A))).coeff 1 : ZMod 4) = 0 at bad
  rw [TensorProduct.lid_tmul, one_smul, coeff_X_one, Int.cast_one] at bad
  exact (by decide : (1 : ZMod 4) ≠ 0) bad

example : split.symm (C 4 * X, monomial 1 (half + 1)) ∈ P.baseChange B := by
  apply (mem_baseChange_powTwoPolynomialConstants_iff 2 _).mpr
  rw [split.apply_symm_apply]
  change C 4 * (X : A) ∈ P
  have hp := (integralTerm 1).property
  change C 4 * (X : A) ^ 1 ∈ P at hp
  simpa only [pow_one] using hp

end PolynomialCongruenceBaseChangeTests
