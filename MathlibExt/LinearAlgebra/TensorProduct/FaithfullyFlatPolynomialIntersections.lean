/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Infinite polynomial subalgebra intersections under faithfully flat extension

The integral polynomial subalgebras `ℤ + 2^n ℤ[X]` intersect in the constants. Over the
faithfully flat coefficient algebra `ℤ × ℤ[1/2]`, the localized component of the variable
belongs to every extended subalgebra but not to the extension of the constants.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Polynomial

namespace Subalgebra

/-- Integral polynomials which become constant modulo `2^n`. -/
def powTwoPolynomialConstants (n : ℕ) : Subalgebra ℤ (Polynomial ℤ) :=
  (Polynomial.CAlgHom (R := ℤ) (A := ZMod (2 ^ n))).range.comap
    (Polynomial.mapAlgHom (Algebra.ofId ℤ (ZMod (2 ^ n))))

private theorem mem_powTwoPolynomialConstants (n : ℕ) (p : Polynomial ℤ) :
    p ∈ powTwoPolynomialConstants n ↔ ∀ k : ℕ, k ≠ 0 → (2 : ℤ) ^ n ∣ p.coeff k := by
  change p.map (Int.castRingHom (ZMod (2 ^ n))) ∈
    (Polynomial.CAlgHom (R := ℤ) (A := ZMod (2 ^ n))).range ↔ _
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨c, hc⟩ k hk
    have h := congrArg (fun q : Polynomial (ZMod (2 ^ n)) ↦ q.coeff k) hc
    change (C c).coeff k = (p.map (Int.castRingHom (ZMod (2 ^ n)))).coeff k at h
    rw [coeff_C, ite_eq_right hk, coeff_map] at h
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff k) (2 ^ n)).mp h.symm
  · intro h
    refine ⟨(p.coeff 0 : ZMod (2 ^ n)), ?_⟩
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro k
    change (C (p.coeff 0 : ZMod (2 ^ n))).coeff k =
      (p.map (Int.castRingHom (ZMod (2 ^ n)))).coeff k
    rw [coeff_C, coeff_map]
    by_cases hk : k = 0
    · subst k; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right hk]
      exact ((ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff k) (2 ^ n)).mpr (by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h k hk)).symm

/-- The intersection of the polynomial subalgebras constant modulo `2^n` is the
subalgebra of integral constants. -/
theorem iInf_powTwoPolynomialConstants : (⨅ n : ℕ, powTwoPolynomialConstants n) = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  have hh := Algebra.mem_iInf.mp hp
  have hz (k : ℕ) (hk : k ≠ 0) : p.coeff k = 0 := by
    by_contra hn
    let d := (p.coeff k).natAbs
    have hd : 0 < d := Int.natAbs_pos.mpr hn
    have hdiv : (2 ^ d : ℕ) ∣ d := by
      have h := (mem_powTwoPolynomialConstants d p).mp (hh d) k hk
      have ht : (2 : ℤ).natAbs = 2 := rfl
      simpa only [Int.natAbs_pow, ht] using Int.natAbs_dvd_natAbs.mpr h
    exact (Nat.lt_two_pow_self : d < 2 ^ d).not_ge (Nat.le_of_dvd hd hdiv)
  apply Algebra.mem_bot.mpr
  refine ⟨p.coeff 0, ?_⟩
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro k
  change (C (p.coeff 0)).coeff k = p.coeff k
  rw [coeff_C]
  by_cases hk : k = 0
  · subst k; rw [ite_eq_left rfl]
  · rw [ite_eq_right hk, hz k hk]

private abbrev L := Localization.Away (2 : ℤ)
private abbrev B := ℤ × L
private abbrev A := Polynomial ℤ

attribute [local instance 1100] Prod.algebra Algebra.toModule

private theorem coefficient_faithfullyFlat : Module.FaithfullyFlat ℤ B := by
  let : Module.Flat ℤ L := IsLocalization.flat L (Submonoid.powers (2 : ℤ))
  let : Module.IsTorsionFree ℤ B := Prod.moduleIsTorsionFree
  let : Module.Flat ℤ B := inferInstance
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  refine ⟨PrimeSpectrum.comap (RingHom.fst ℤ L) p, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  rfl

private theorem balanceMul {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (r : R) (s : S) (t : T) :
    s ⊗ₜ[R] (algebraMap R T r * t) = (algebraMap R S r * s) ⊗ₜ[R] t := by
  calc
    _ = s ⊗ₜ[R] (r • t) := by rw [Algebra.smul_def]
    _ = (r • s) ⊗ₜ[R] t := (TensorProduct.smul_tmul r s t).symm
    _ = _ := by rw [Algebra.smul_def]

private def reciprocal (n : ℕ) : L :=
  IsLocalization.mk' L 1 (⟨(2 : ℤ) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (2 : ℤ))

private def reader : B ⊗[ℤ] A →ₗ[B] B :=
  (Algebra.TensorProduct.rid ℤ B B).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor B B (lcoeff ℤ 1))

private theorem reader_tmul (b : B) (p : A) :
    reader (b ⊗ₜ[ℤ] p) = algebraMap ℤ B (p.coeff 1) * b := by
  simp only [reader, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
    AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.rid_tmul, lcoeff_apply, Algebra.smul_def]

/-- Over the faithfully flat ring `ℤ × ℤ[1/2]`, the localized variable belongs to every
extended polynomial subalgebra of the chain, but not to the extension of its intersection. -/
theorem faithfullyFlat_polynomial_baseChange_iInf_counterexample :
    let B := ℤ × Localization.Away (2 : ℤ)
    let t : B ⊗[ℤ] Polynomial ℤ := ((0, 1) : B) ⊗ₜ[ℤ] (X : Polynomial ℤ)
    Module.FaithfullyFlat ℤ B ∧
      t ∈ (⨅ n : ℕ, (powTwoPolynomialConstants n).baseChange B) ∧
      t ∉ (⨅ n : ℕ, powTwoPolynomialConstants n).baseChange B := by
  refine ⟨coefficient_faithfullyFlat, Algebra.mem_iInf.mpr fun n ↦ ?_, ?_⟩
  · let p : A := C ((2 : ℤ) ^ n) * X
    have hp : p ∈ powTwoPolynomialConstants n := by
      apply (mem_powTwoPolynomialConstants n p).mpr
      intro k _
      exact ⟨(X : A).coeff k, coeff_C_mul X⟩
    refine ⟨((0, reciprocal n) : B) ⊗ₜ[ℤ] (⟨p, hp⟩ : powTwoPolynomialConstants n), ?_⟩
    change ((0, reciprocal n) : B) ⊗ₜ[ℤ] (algebraMap ℤ A ((2 : ℤ) ^ n) * X) = _
    rw [balanceMul]
    have h : algebraMap ℤ B ((2 : ℤ) ^ n) * ((0, reciprocal n) : B) = (0, 1) := by
      apply Prod.ext
      · change (2 : ℤ) ^ n * 0 = 0
        exact mul_zero _
      · change algebraMap ℤ L ((2 : ℤ) ^ n) * reciprocal n = 1
        exact (IsLocalization.mk'_spec' (M := Submonoid.powers (2 : ℤ)) L 1
          ⟨(2 : ℤ) ^ n, ⟨n, rfl⟩⟩).trans (map_one _)
    rw [h]
  · rw [iInf_powTwoPolynomialConstants]
    rintro ⟨z, hz⟩
    let g := Algebra.TensorProduct.map (AlgHom.id B B) (⊥ : Subalgebra ℤ A).val
    have hzero (w : B ⊗[ℤ] ↥(⊥ : Subalgebra ℤ A)) : reader (g w) = 0 := by
      induction w using TensorProduct.inductionOn with
      | tmul b p =>
        obtain ⟨c, hc⟩ := Algebra.mem_bot.mp p.property
        change reader (b ⊗ₜ[ℤ] p.val) = 0
        change C c = p.val at hc
        rw [reader_tmul, ← hc, coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), map_zero, zero_mul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    have he := hzero z
    change g z = ((0, 1) : B) ⊗ₜ[ℤ] (X : A) at hz
    rw [hz, reader_tmul, coeff_X_one, map_one, one_mul] at he
    let : IsDomain L := Localization.Away.isDomain (by decide : (2 : ℤ) ≠ 0)
    exact one_ne_zero (congrArg Prod.snd he)

end Subalgebra
