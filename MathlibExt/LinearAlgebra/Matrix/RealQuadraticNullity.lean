/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Nullities of powers at a nonreal conjugate pair -/

open Module LinearMap Polynomial
open scoped ComplexConjugate

namespace Matrix

variable {ι : Type*} [Fintype ι]

private abbrev cplx (M : Matrix ι ι ℝ) := M.map Complex.ofRealHom

private lemma real_part_mulVec (M : Matrix ι ι ℝ) (v : ι → ℂ) (i : ι) :
    ((cplx M *ᵥ v) i).re = (M *ᵥ (fun j => (v j).re)) i := by
  simp [mulVec, dotProduct, cplx, Complex.re_sum, Complex.mul_re]

private lemma imag_part_mulVec (M : Matrix ι ι ℝ) (v : ι → ℂ) (i : ι) :
    ((cplx M *ᵥ v) i).im = (M *ᵥ (fun j => (v j).im)) i := by
  simp [mulVec, dotProduct, cplx, Complex.im_sum, Complex.mul_im]

private def kernelParts (M : Matrix ι ι ℝ) :
    (ker (cplx M).mulVecLin).restrictScalars ℝ ≃ₗ[ℝ] ker M.mulVecLin × ker M.mulVecLin where
  toFun v :=
    (⟨fun j => (v.val j).re, by
       have h : cplx M *ᵥ v.val = 0 := v.property
       apply funext; intro i; change (M *ᵥ _) i = 0; rw [← real_part_mulVec, h]; rfl⟩,
     ⟨fun j => (v.val j).im, by
       have h : cplx M *ᵥ v.val = 0 := v.property
       apply funext; intro i; change (M *ᵥ _) i = 0; rw [← imag_part_mulVec, h]; rfl⟩)
  invFun v := ⟨fun j => ⟨v.1.val j, v.2.val j⟩, by
    have h₁ : M *ᵥ v.1.val = 0 := v.1.property
    have h₂ : M *ᵥ v.2.val = 0 := v.2.property
    apply funext; intro i; apply Complex.ext
    · change ((cplx M *ᵥ _) i).re = 0; rw [real_part_mulVec]; exact congrFun h₁ i
    · change ((cplx M *ᵥ _) i).im = 0; rw [imag_part_mulVec]; exact congrFun h₂ i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := by
    apply Prod.ext <;> apply Subtype.ext <;> funext j
    · change ((r : ℂ) * v.val j).re = r * (v.val j).re; simp [Complex.mul_re]
    · change ((r : ℂ) * v.val j).im = r * (v.val j).im; simp [Complex.mul_im]

private lemma nullity_cplx (M : Matrix ι ι ℝ) :
    finrank ℂ (ker (cplx M).mulVecLin) = finrank ℝ (ker M.mulVecLin) := by
  have h := (kernelParts M).finrank_eq
  change finrank ℝ (ker (cplx M).mulVecLin) = _ at h
  rw [finrank_real_of_complex, finrank_prod] at h; omega

private lemma conj_ker (M : Matrix ι ι ℂ) (v : ι → ℂ) (hv : M *ᵥ v = 0) :
    M.map (starRingEnd ℂ) *ᵥ (fun i => conj (v i)) = 0 := by
  ext i; exact ((starRingEnd ℂ).map_mulVec M v i).symm.trans (by rw [hv]; simp)

private def conjugateKernel (M : Matrix ι ι ℂ) :
    (ker M.mulVecLin).restrictScalars ℝ ≃ₗ[ℝ]
      (ker (M.map (starRingEnd ℂ)).mulVecLin).restrictScalars ℝ where
  toFun v := ⟨fun i => conj (v.val i), conj_ker M v.val v.property⟩
  invFun v := ⟨fun i => conj (v.val i), by
    have h := conj_ker (M.map (starRingEnd ℂ)) v.val v.property
    simpa [Matrix.map_map, Function.comp_def] using h⟩
  left_inv v := Subtype.ext (funext fun i => Complex.conj_conj _)
  right_inv v := Subtype.ext (funext fun i => Complex.conj_conj _)
  map_add' v w := Subtype.ext (funext fun i => map_add _ _ _)
  map_smul' r v := Subtype.ext (funext fun i => (Complex.conjAe.toLinearEquiv.map_smul r (v.val i)))

private lemma nullity_conj (M : Matrix ι ι ℂ) :
    finrank ℂ (ker M.mulVecLin) = finrank ℂ (ker (M.map (starRingEnd ℂ)).mulVecLin) := by
  have h := (conjugateKernel M).finrank_eq
  change finrank ℝ (ker M.mulVecLin) = finrank ℝ (ker (M.map (starRingEnd ℂ)).mulVecLin) at h
  rw [finrank_real_of_complex, finrank_real_of_complex] at h; omega

variable [DecidableEq ι]

private lemma map_scalar_one {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) :
    f.mapMatrix (a • (1 : Matrix ι ι K)) = f a • (1 : Matrix ι ι L) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- **Real quadratic power nullities at a pair of conjugate roots.**
Let $A$ be a real square matrix, $a,b$ real with $b\ne0$, and $k\ge0$. The complex nullities
of $(A-(a+bi)I)^k$ and $(A-(a-bi)I)^k$ are equal. The real nullity of
$((A-aI)^2+b^2 I)^k$ is twice their common value. No eigenvalue assumption is needed.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*, MATH 251,
[pp. 1–2](https://math.mcgill.ca/labute/courses/251.04/jordan3.pdf), for the conjugate
factorization and the half-nullity used to count real Jordan blocks. -/
public theorem real_quadratic_power_nullity (A : Matrix ι ι ℝ) (a b : ℝ) (hb : b ≠ 0) (k : ℕ) :
    let T := Matrix.toLinAlgEquiv' (A.map Complex.ofRealHom)
    let d (z : ℂ) := finrank ℂ (ker ((T - algebraMap ℂ (Module.End ℂ (ι → ℂ)) z) ^ k))
    let Q := (A - a • (1 : Matrix ι ι ℝ)) ^ 2 + b ^ 2 • (1 : Matrix ι ι ℝ)
    d (a - b * Complex.I) = d (a + b * Complex.I) ∧
      finrank ℝ (ker (Matrix.toLinAlgEquiv' (Q ^ k))) = 2 * d (a + b * Complex.I) := by
  classical
  intro T d Q
  let z : ℂ := a + b * Complex.I
  let w : ℂ := a - b * Complex.I
  have hconj : conj z = w := by simp [z, w, sub_eq_add_neg]
  have hne : z ≠ w := by
    intro he; have hi := congrArg Complex.im he
    simp [z, w, Complex.mul_im] at hi; exact hb (by linarith)
  let Z (t : ℂ) := cplx A - t • (1 : Matrix ι ι ℂ)
  have hZ (t : ℂ) : toLinAlgEquiv' ((Z t) ^ k) =
      (T - algebraMap ℂ (Module.End ℂ (ι → ℂ)) t) ^ k := by
    simp [Z, T, cplx, Algebra.algebraMap_eq_smul_one]
  have hcA : (starRingEnd ℂ).mapMatrix (cplx A) = cplx A := by ext i j; simp [cplx]
  have hcZ : ((Z z) ^ k).map (starRingEnd ℂ) = (Z w) ^ k := by
    change (starRingEnd ℂ).mapMatrix ((Z z) ^ k) = _
    simp only [Z, map_pow, map_sub, map_scalar_one, hcA, hconj]
  have hc : d w = d z := by
    change finrank ℂ (ker ((T - _) ^ k)) = finrank ℂ (ker ((T - _) ^ k))
    rw [← hZ w, ← hZ z, ← hcZ]; exact (nullity_conj _).symm
  refine ⟨hc, ?_⟩
  let P : ℂ[X] := X - C z
  let R : ℂ[X] := X - C w
  have hcop : IsCoprime (P ^ k) (R ^ k) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hprod : P * R = (X - C (a : ℂ)) ^ 2 + C ((b : ℂ) ^ 2) := by
    have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    simp only [P, R, z, w, map_add, map_sub, map_mul, map_pow]
    linear_combination -(C (b : ℂ)) ^ 2 * hI
  have hreal : Complex.ofRealHom.mapMatrix (Q ^ k) =
      ((cplx A - (a : ℂ) • 1) ^ 2 + (b : ℂ) ^ 2 • 1) ^ k := by
    simp only [Q, map_pow, map_sub, map_add, map_scalar_one]; rfl
  have hlin : toLinAlgEquiv' (cplx (Q ^ k)) = aeval T (P ^ k * R ^ k) := by
    rw [← mul_pow, hprod]; change toLinAlgEquiv' (Complex.ofRealHom.mapMatrix (Q ^ k)) = _
    rw [hreal]; simp only [map_pow, map_add, map_sub, map_smul, map_one, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]; rfl
  have hd := Polynomial.disjoint_ker_aeval_of_isCoprime T hcop
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (ker (aeval T (P ^ k)))
    (ker (aeval T (R ^ k)))
  rw [hd.eq_bot, finrank_bot, add_zero, Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop]
    at hdim
  change finrank ℝ (ker (Q ^ k).mulVecLin) = 2 * d z
  rw [← nullity_cplx]
  change finrank ℂ (ker (toLinAlgEquiv' (cplx (Q ^ k)))) = _
  rw [hlin, hdim]
  have e (t : ℂ) : finrank ℂ (ker (aeval T ((X - C t) ^ k))) = d t := by
    have ee : aeval T ((X - C t) ^ k) = (T - algebraMap ℂ (Module.End ℂ (ι → ℂ)) t) ^ k := by
      rw [map_pow, map_sub, aeval_X, aeval_C]
    exact congrArg (fun f : Module.End ℂ (ι → ℂ) => finrank ℂ (ker f)) ee
  rw [e z, e w, hc, two_mul]

end Matrix
