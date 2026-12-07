/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatPolynomialIntersections
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# The split scalar-extension range of a congruence polynomial subalgebra

After extending scalars to `ℤ × ℤ[1/2]`, the integral polynomial component retains its
congruence condition. The localized component is unrestricted: every monomial can be
lifted by transferring the modulus from the polynomial to its localized tensor coefficient.
-/

@[expose] public noncomputable section

open Polynomial
open scoped TensorProduct

namespace Subalgebra

attribute [local instance 1100] Prod.algebra Algebra.toModule

private abbrev L := Localization.Away (2 : ℤ)
private abbrev B := ℤ × L
private abbrev A := Polynomial ℤ

/-- Split the coefficient tensor by the binary tensor-product equivalence, the integral
left unitor, and the polynomial coefficient-extension equivalence. -/
def splitLocalizedPolynomial :
    ((ℤ × Localization.Away (2 : ℤ)) ⊗[ℤ] Polynomial ℤ) ≃+
      Polynomial ℤ × Polynomial (Localization.Away (2 : ℤ)) :=
  let L := Localization.Away (2 : ℤ)
  let A := Polynomial ℤ
  let e : L ⊗[ℤ] A ≃ₐ[L] Polynomial L := AddMonoidAlgebra.scalarTensorEquiv ℤ L
  (TensorProduct.prodLeft ℤ ℤ ℤ L A).toAddEquiv.trans
    ((TensorProduct.lid ℤ A).toAddEquiv.prodCongr e.toAddEquiv)

private theorem split_tmul (r : ℤ) (s : L) (p : A) :
    splitLocalizedPolynomial ((r, s) ⊗ₜ[ℤ] p) =
      (r • p, (AddMonoidAlgebra.scalarTensorEquiv ℤ L : L ⊗[ℤ] A ≃ₐ[L] Polynomial L)
        (s ⊗ₜ[ℤ] p)) := rfl

private abbrev extension (n : ℕ) :=
  Algebra.TensorProduct.map (AlgHom.id B B) (powTwoPolynomialConstants n).val

private theorem scaledMonomial_mem (n k : ℕ) :
    monomial k ((2 : ℤ) ^ n) ∈ powTwoPolynomialConstants n := by
  change (monomial k ((2 : ℤ) ^ n)).map (Int.castRingHom (ZMod (2 ^ n))) ∈
    (Polynomial.CAlgHom (R := ℤ) (A := ZMod (2 ^ n))).range
  rw [Polynomial.map_monomial]
  have hz : Int.castRingHom (ZMod (2 ^ n)) ((2 : ℤ) ^ n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (dvd_refl ((2 : ℤ) ^ n)))
  rw [hz, monomial_zero_right]
  exact zero_mem _

private theorem balance {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (r : R) (s : S) (t : T) :
    s ⊗ₜ[R] (algebraMap R T r * t) = (algebraMap R S r * s) ⊗ₜ[R] t := by
  calc
    _ = s ⊗ₜ[R] (r • t) := by rw [Algebra.smul_def]
    _ = (r • s) ⊗ₜ[R] t := (TensorProduct.smul_tmul r s t).symm
    _ = _ := by rw [Algebra.smul_def]

private theorem exists_localized (n : ℕ) (q : Polynomial L) :
    ∃ z : B ⊗[ℤ] powTwoPolynomialConstants n,
      splitLocalizedPolynomial (extension n z) = (0, q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]; simp⟩
  | monomial k c =>
    let d : Submonoid.powers (2 : ℤ) := ⟨(2 : ℤ) ^ n, ⟨n, rfl⟩⟩
    let frac : L := IsLocalization.mk' L 1 d * c
    refine ⟨((0, frac) : B) ⊗ₜ[ℤ] ⟨_, scaledMonomial_mem n k⟩, ?_⟩
    change splitLocalizedPolynomial (((0, frac) : B) ⊗ₜ[ℤ] monomial k ((2 : ℤ) ^ n)) = _
    rw [← C_mul_X_pow_eq_monomial, C_eq_algebraMap, balance]
    have hc : algebraMap ℤ B ((2 : ℤ) ^ n) * ((0, frac) : B) = (0, c) := by
      apply Prod.ext
      · exact mul_zero _
      · change algebraMap ℤ L ((2 : ℤ) ^ n) * (IsLocalization.mk' L 1 d * c) = c
        rw [← mul_assoc, IsLocalization.mk'_spec' L 1 d, map_one, one_mul]
    rw [hc, split_tmul, zero_smul]
    congr 1
    apply (AddMonoidAlgebra.scalarTensorEquiv ℤ L : L ⊗[ℤ] A ≃ₐ[L] Polynomial L).eq_symm_apply.mp
    rw [X_pow_eq_monomial]
    exact (AddMonoidAlgebra.scalarTensorEquiv_symm_single (R := ℤ) k c).symm

/-- Under `splitLocalizedPolynomial`, the scalar-extension image consists of precisely the
pairs whose integral component is constant modulo `2^n`, with arbitrary localized component. -/
theorem mem_baseChange_powTwoPolynomialConstants_iff (n : ℕ)
    (z : (ℤ × Localization.Away (2 : ℤ)) ⊗[ℤ] Polynomial ℤ) :
    z ∈ (powTwoPolynomialConstants n).baseChange (ℤ × Localization.Away (2 : ℤ)) ↔
      (splitLocalizedPolynomial z).1 ∈ powTwoPolynomialConstants n := by
  constructor
  · rintro ⟨w, rfl⟩
    change (splitLocalizedPolynomial (extension n w)).1 ∈ powTwoPolynomialConstants n
    induction w using TensorProduct.inductionOn with
    | tmul b p =>
      rcases b with ⟨r, s⟩
      change (splitLocalizedPolynomial ((r, s) ⊗ₜ[ℤ] p.val)).1 ∈ _
      rw [split_tmul]
      exact (powTwoPolynomialConstants n).toSubmodule.smul_mem r p.property
    | add x y hx hy =>
      rw [map_add, map_add]
      exact (powTwoPolynomialConstants n).add_mem hx hy
  · intro hz
    obtain ⟨w, hw⟩ := exists_localized n (splitLocalizedPolynomial z).2
    let p : powTwoPolynomialConstants n := ⟨_, hz⟩
    refine ⟨((1, 0) : B) ⊗ₜ[ℤ] p + w, ?_⟩
    change extension n (((1, 0) : B) ⊗ₜ[ℤ] p + w) = z
    apply splitLocalizedPolynomial.injective
    rw [map_add, map_add, hw]
    change splitLocalizedPolynomial (((1, 0) : B) ⊗ₜ[ℤ] p.val) + (0, _) = _
    rw [split_tmul, one_smul, TensorProduct.zero_tmul, map_zero]
    exact Prod.ext (add_zero _) (zero_add _)

end Subalgebra
