/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ZInQKernel/Contrib/EisensteinWt2/Defs.lean`, `ZInQKernel/Contrib/EisensteinWt2/Transform.lean`,
`ZInQKernel/Contrib/EisensteinWt2/QExpansion.lean` and `ZInQKernel/Contrib/EisensteinWt2/Form.lean`
(Deicyde/diophantine-z-q, commit a521d8c0c2240de0e9e3195419075dd27c15a534):
Copyright 2026 the contributors to Deicyde/diophantine-z-q.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy
-/

/-
Changes from the source files named above:

* The function is the existing `WLight.weierstrassTorsion N v`, the value
  `(2πi)⁻² ℘(ℤτ + ℤ; ((v 0).val τ + (v 1).val) / N)` at a label `v : Fin 2 → ZMod N`, in place of
  the source's `wpTorsion N v = ℘(ℤτ + ℤ; (v₀ τ + v₁) / N)` at an integer vector `v ∉ Nℤ²`; the
  period pair is `WLight.periodPairOfTau`, and `SL₂(ℤ)` acts on labels by `WLight.labelVecMul`.
  The source's `wpTorsion` survives as the private `wpInt`.
* Renamed: `wpTorsion_smul` and `wpTorsion_slash` to `weierstrassTorsion_smul` and
  `weierstrassTorsion_slash`, now stated for labels (the integer-vector law is kept privately as
  `wpInt_smul`); `wpTorsionMF` to `weierstrassTorsionMF`; `wpTorsionMF_apply` to
  `coe_weierstrassTorsionMF`; `hasSum_wpTorsion_qExpansion` and `hasSum_wpTorsionMF_qExpansion` to
  `hasSum_weierstrassTorsion_qExpansion`. The coefficients `wpConst` and `wpCoeff` became the single
  sequence `weierstrassTorsionCoeff`, normalized by `(2πi)⁻²`, whose constant term is written as
  `1 / 12 + ζ ^ a₂ / (1 - ζ ^ a₂) ^ 2` (if `v 0 = 0`) instead of with the series
  `∑ₙ (v₁ / N + n)⁻²`.
* Holomorphy (the source's `Holomorphic.lean`, not adapted) and boundedness at `i∞`
  (`isBoundedAtImInfty_wpTorsion`) come from `ModularForm.weierstrassP_torsion_qExpansion_package`.
  The `q`-expansion is derived from the closed form in `ModularForm.weierstrassP_qExpansion_package`
  instead of summing the lattice series row by row. Of the source's `q`-expansion file only
  `norm_qN_lt_one`, `hasSum_divisorsAntidiagonal`, `wpTerm` (normalized, as `qTerm`) and
  `sum_divisorsAntidiagonal_wpTerm` (as `sum_divisorsAntidiagonal_qTerm`) are kept, as private
  declarations; `rowSum` and its lemmas, `hasSum_rowSum_pnat`, `hasSum_comp_affine`, `piece` and
  its lemmas, `wpTerm_eq`, `rowSum_zero`, `hasSum_rows`, `hasSum_wpTerm`, the norm lemmas and
  `norm_wpCoeff_le` are dropped.
* Made private: `latticePt`, `latticePt_mem`, `latticePt_injective`, `latticeEquiv`,
  `hasSum_wpTorsion` (as `hasSum_wpInt`), `wpTorsion_add_smul` (as `wpInt_add_smul`),
  `denomSL_ne_zero`, `vecMul_apply_zero`, `vecMul_apply_one`, `latticePt_smul` and `vecMulEquiv`.
  Dropped: `linearIndependent_tau_one`, `periodPair`, `periodPair_ω₁` and `periodPair_ω₂` (for
  `WLight.periodPairOfTau`), `torsionPoint`, `latticeEquiv_apply`, `wpTorsion_eq_tsum`,
  `torsionPoint_sub_latticePt`, `latticePt_sub_ne_zero`, `exists_vecMul_eq_add_smul_of_mem_Gamma`
  and `wpTorsion_vecMul_of_mem_Gamma` (for the private `wpInt_eq_of_cast_eq` and
  `labelVecMul_of_mem_Gamma`), `wpTorsionSIF`, `wpTorsionSIF_apply`, `not_dvd_vecMul` (for
  `WLight.labelVecMul_ne_zero`) and `wpTorsionMF_slash`.
* Added: `coeff_qExpansion_weierstrassTorsionMF`, and private helpers for labels (`liftZ` and its
  lemmas) and for deriving the `q`-expansion from the closed form.
* Dropped the namespace `ZInQ.Contrib.EisensteinWt2` for `WLight`; module-system header with
  narrow imports; `=>` became `↦`; docstrings rewritten to state every hypothesis; references
  added.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LevelNStructure
public import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPQExpansion
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionQExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# The Weierstrass function at `N`-torsion points as a modular form of weight two

Let `N ≥ 1` (`[NeZero N]`) and let `v : Fin 2 → ZMod N` be a torsion label, with representatives
`a₁ = (v 0).val` and `a₂ = (v 1).val` in `[0, N)`. The function `WLight.weierstrassTorsion N v` is
`τ ↦ (2πi)⁻² ℘(ℤτ + ℤ; (a₁ τ + a₂) / N)` on the upper half-plane, where `℘(Λ; z)` is
the Weierstrass function `PeriodPair.weierstrassP` of the lattice `Λ`: up to the factor `(2πi)⁻²`,
the value of `℘` at the `N`-torsion point of `ℂ / (ℤτ + ℤ)` that `v` names. The group `SL₂(ℤ)`
acts on labels on the right by `v ↦ v γ = WLight.labelVecMul N v γ`, the row vector `v` times the
reduction of `γ` modulo `N`.

For `v ≠ 0` this file shows that `weierstrassTorsion N v` is a modular form of weight two for
`Γ(N)`, and expands it in powers of `q_N = exp (2πiτ / N)`.

## Main results

* `WLight.weierstrassTorsion_smul`, `WLight.weierstrassTorsion_slash`: the transformation law
  `weierstrassTorsion N v ∣[2] γ = weierstrassTorsion N (v γ)` for `γ ∈ SL₂(ℤ)`.
* `WLight.weierstrassTorsionMF`: `weierstrassTorsion N v` as an element of
  `ModularForm Γ(N) 2`.
* `WLight.weierstrassTorsionCoeff`, `WLight.hasSum_weierstrassTorsion_qExpansion`: the expansion
  `weierstrassTorsion N v τ = ∑_{r ≥ 0} c_r q_N ^ r`, with divisor sums as coefficients.
* `WLight.coeff_qExpansion_weierstrassTorsionMF`: the `c_r` are the coefficients of the
  `q`-expansion of width `N` of the modular form.

## Implementation notes

Holomorphy on the upper half-plane and boundedness at `i∞` come from
`ModularForm.weierstrassP_torsion_qExpansion_package`. The `q`-expansion is derived from the closed
form in `ModularForm.weierstrassP_qExpansion_package`: its first term is expanded as a geometric
series and its double series is reindexed and regrouped by `r = d k`. The transformation law comes
from the lattice sum `PeriodPair.hasSum_weierstrassP`, as `γ = !![a, b; c, d]` maps the lattice
`ℤτ + ℤ` onto `(cτ + d)⁻¹ (ℤτ + ℤ)`; with it, boundedness at `i∞` gives boundedness at every cusp,
since `v γ ≠ 0`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, Section 4.6, *Eisenstein series of weight 2*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, Chapter I, *Elliptic and Modular Functions*.
-/

public section

noncomputable section

open Complex Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Manifold

namespace WLight

section Lattice

/-- The lattice point `x₀ τ + x₁` of `ℤτ + ℤ`. -/
private def latticePt (x : Fin 2 → ℤ) (τ : ℍ) : ℂ := (x 0 : ℂ) * τ + x 1

private lemma latticePt_mem (x : Fin 2 → ℤ) (τ : ℍ) :
    latticePt x τ ∈ (periodPairOfTau τ).lattice :=
  PeriodPair.mem_lattice.mpr ⟨x 0, x 1, by simp [latticePt]⟩

private lemma latticePt_injective (τ : ℍ) :
    Function.Injective fun x : Fin 2 → ℤ ↦ latticePt x τ := by
  intro x y h
  simp only [latticePt] at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.add_re, Complex.mul_re, sub_zero] at him hre
  have h0 : x 0 = y 0 := by
    have : ((x 0 : ℝ) - y 0) * τ.im = 0 := by
      rw [sub_mul]
      simpa [UpperHalfPlane.coe_im] using sub_eq_zero.mpr him
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast sub_eq_zero.mp h1
    · exact absurd h1 τ.im_pos.ne'
  have h1 : x 1 = y 1 := by
    rw [h0] at hre
    exact_mod_cast add_left_cancel hre
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The parametrization `ℤ² ≃ ℤτ + ℤ`, `x ↦ x₀ τ + x₁`. -/
private def latticeEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ (periodPairOfTau τ).lattice :=
  Equiv.ofBijective (fun x ↦ ⟨latticePt x τ, latticePt_mem x τ⟩) <| by
    refine ⟨fun x y h ↦ latticePt_injective τ (congrArg Subtype.val h), ?_⟩
    rintro ⟨l, hl⟩
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hl
    exact ⟨![m, n], Subtype.ext (by simpa [latticePt] using hmn)⟩

/-- `℘(ℤτ + ℤ; (x₀ τ + x₁) / N)` for an integer vector `x`. -/
private def wpInt (N : ℕ) (x : Fin 2 → ℤ) (τ : ℍ) : ℂ :=
  (periodPairOfTau τ).weierstrassP (latticePt x τ / N)

/-- The lattice sum for `wpInt`. -/
private lemma hasSum_wpInt (N : ℕ) (x : Fin 2 → ℤ) (τ : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦
      1 / (latticePt x τ / N - latticePt y τ) ^ 2 - 1 / latticePt y τ ^ 2) (wpInt N x τ) :=
  (Equiv.hasSum_iff (latticeEquiv τ)).mpr (PeriodPair.hasSum_weierstrassP _ _)

/-- `wpInt N x` depends only on `x` modulo `N`. -/
private lemma wpInt_add_smul (N : ℕ) (x w : Fin 2 → ℤ) (τ : ℍ) :
    wpInt N (x + (N : ℤ) • w) τ = wpInt N x τ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have h : latticePt (x + (N : ℤ) • w) τ / N = latticePt x τ / N + latticePt w τ := by
      simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      field_simp
      ring
    rw [wpInt, wpInt, h]
    exact PeriodPair.weierstrassP_add_coe _ _ (latticeEquiv τ w)

/-- Two integer vectors that agree modulo `N` give the same value. -/
private lemma wpInt_eq_of_cast_eq {N : ℕ} {x y : Fin 2 → ℤ}
    (h : ∀ i, (x i : ZMod N) = (y i : ZMod N)) (τ : ℍ) : wpInt N x τ = wpInt N y τ := by
  have hdvd (i : Fin 2) : (N : ℤ) ∣ y i - x i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i)
  have hy : y = x + (N : ℤ) • fun i ↦ (y i - x i) / N := by
    funext i
    simp [Int.mul_ediv_cancel' (hdvd i)]
  rw [hy, wpInt_add_smul]

/-- The automorphy factor `cτ + d` of `γ ∈ SL₂(ℤ)` does not vanish on the upper half-plane. -/
private lemma denomSL_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hc : γ 1 0 = 0 := by
    have : (γ 1 0 : ℝ) * τ.im = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 τ.im_pos.ne'
  have hd : γ 1 1 = 0 := by
    have hre := congrArg Complex.re h
    simp only [hc, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re, Complex.zero_re] at hre
    exact_mod_cast hre
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet

private lemma vecMul_apply_zero (x : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = x 0 * γ 0 0 + x 1 * γ 1 0 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma vecMul_apply_one (x : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 = x 0 * γ 0 1 + x 1 * γ 1 1 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `x₀ (γτ) + x₁ = ((xγ)₀ τ + (xγ)₁) / (cτ + d)`. -/
private lemma latticePt_smul (γ : SL(2, ℤ)) (x : Fin 2 → ℤ) (τ : ℍ) :
    latticePt x (γ • τ) =
      latticePt (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
  have hD := denomSL_ne_zero γ τ
  have hsmul : ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [eq_div_iff hD, latticePt, latticePt, hsmul, vecMul_apply_zero, vecMul_apply_one, add_mul,
    mul_assoc, div_mul_cancel₀ _ hD]
  push_cast
  ring

/-- Right multiplication by `γ ∈ SL₂(ℤ)` as a permutation of `ℤ²`. -/
private def vecMulEquiv (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun x := x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)
  invFun x := x ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  left_inv x := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv x := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]

/-- The transformation law for integer vectors. -/
private lemma wpInt_smul (N : ℕ) (x : Fin 2 → ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    wpInt N x (γ • τ) = ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 *
      wpInt N (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  set D : ℂ := (γ 1 0 : ℂ) * τ + γ 1 1 with hDdef
  have h1 := hasSum_wpInt N x (γ • τ)
  have h2 := hasSum_wpInt N (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ
  have h3 := ((Equiv.hasSum_iff (vecMulEquiv γ)).mpr h2).mul_left (D ^ 2)
  refine h1.unique (h3.congr_fun fun y ↦ ?_)
  have hz : latticePt x (γ • τ) / N - latticePt y (γ • τ) =
      (latticePt (x ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ / N -
        latticePt (y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ) / D := by
    rw [latticePt_smul, latticePt_smul, sub_div, div_div, div_div, mul_comm (N : ℂ) D]
  simp only [Function.comp_apply, vecMulEquiv, Equiv.coe_fn_mk]
  rw [hz, latticePt_smul, div_pow, div_pow, one_div_div, one_div_div, mul_sub, mul_one_div,
    mul_one_div]

end Lattice

section Transform

variable {N : ℕ} [NeZero N]

/-- The representatives `((v 0).val, (v 1).val)` of `v`, as an integer vector. -/
private def liftZ (v : Fin 2 → ZMod N) : Fin 2 → ℤ := fun i ↦ ((v i).val : ℤ)

private lemma weierstrassTorsion_eq_wpInt (v : Fin 2 → ZMod N) (τ : ℍ) :
    weierstrassTorsion N v τ = ((2 * π * I) ^ 2)⁻¹ * wpInt N (liftZ v) τ := by
  simp only [weierstrassTorsion, wpInt, latticePt, liftZ, Int.cast_natCast]

private lemma cast_liftZ (v : Fin 2 → ZMod N) (i : Fin 2) : ((liftZ v i : ℤ) : ZMod N) = v i := by
  simp [liftZ]

private lemma cast_liftZ_vecMul (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (i : Fin 2) :
    (((liftZ v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) i : ℤ) : ZMod N) = labelVecMul N v γ i := by
  rw [labelVecMul_apply]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, cast_liftZ]

/-- **The transformation law of the Weierstrass function at `N`-torsion points.** For `N ≥ 1`,
any label `v : Fin 2 → ZMod N` (`v = 0` allowed), `γ = !![a, b; c, d] ∈ SL₂(ℤ)` and `τ` in the
upper half-plane, `weierstrassTorsion N v (γ • τ) = (cτ + d) ^ 2 * weierstrassTorsion N (v γ) τ`,
where `v γ = labelVecMul N v γ` is the row vector `v` times the reduction of `γ` modulo `N`. -/
theorem weierstrassTorsion_smul (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    weierstrassTorsion N v (γ • τ) = ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2 *
      weierstrassTorsion N (labelVecMul N v γ) τ := by
  rw [weierstrassTorsion_eq_wpInt, weierstrassTorsion_eq_wpInt, wpInt_smul,
    wpInt_eq_of_cast_eq (y := liftZ _) (fun i ↦ by rw [cast_liftZ_vecMul, cast_liftZ]) τ]
  ring

/-- **The transformation law, in slash form.** For `N ≥ 1`, any label `v : Fin 2 → ZMod N`
(`v = 0` allowed) and `γ ∈ SL₂(ℤ)`, the weight-two slash `weierstrassTorsion N v ∣[2] γ` is
`weierstrassTorsion N (labelVecMul N v γ)`, the function at the label `v γ`. -/
theorem weierstrassTorsion_slash (v : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    weierstrassTorsion N v ∣[(2 : ℤ)] γ = weierstrassTorsion N (labelVecMul N v γ) := by
  funext τ
  have hD := denomSL_ne_zero γ τ
  rw [SL_slash_apply, weierstrassTorsion_smul]
  have hden : denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ))
      τ = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    simp [denom]
  rw [hden, _root_.zpow_neg, zpow_two, ← sq, mul_comm (((γ 1 0 : ℂ) * τ + γ 1 1) ^ 2), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hD), mul_one]

omit [NeZero N] in
private lemma labelVecMul_of_mem_Gamma (v : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    labelVecMul N v γ = v := by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hγ
  funext i
  fin_cases i <;> simp [labelVecMul_apply, h00, h01, h10, h11]

omit [NeZero N] in
private lemma val_ne_zero_or_val_ne_zero {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    (v 0).val ≠ 0 ∨ (v 1).val ≠ 0 := by
  rw [← not_and_or]
  rintro ⟨h0, h1⟩
  apply hv
  funext i
  fin_cases i
  · exact (ZMod.val_eq_zero (v 0)).mp h0
  · exact (ZMod.val_eq_zero (v 1)).mp h1

/-- Holomorphy and boundedness at `i∞`, from
`ModularForm.weierstrassP_torsion_qExpansion_package`. -/
private lemma mdifferentiable_and_isBoundedAtImInfty {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (weierstrassTorsion N v) ∧
      IsBoundedAtImInfty (weierstrassTorsion N v) := by
  have h := (ModularForm.weierstrassP_torsion_qExpansion_package N (NeZero.ne N) periodPairOfTau
    fun τ ↦ ⟨rfl, rfl⟩).1 (v 0).val (v 1).val (ZMod.val_lt _) (ZMod.val_lt _)
    (val_ne_zero_or_val_ne_zero hv)
  exact ⟨h.1, h.2.2.1⟩

end Transform

section Form

variable (N : ℕ) [NeZero N]

/-- **The Weierstrass function at an `N`-torsion point is a modular form of weight two for
`Γ(N)`.** For `N ≥ 1` and a nonzero label `v : Fin 2 → ZMod N`, this is
`τ ↦ (2πi)⁻² ℘(ℤτ + ℤ; ((v 0).val τ + (v 1).val) / N)` (`weierstrassTorsion N v`) as an element of
`ModularForm Γ(N) 2`. -/
def weierstrassTorsionMF {v : Fin 2 → ZMod N} (hv : v ≠ 0) : ModularForm Γ(N) 2 where
  toFun := weierstrassTorsion N v
  slash_action_eq' A hA := by
    obtain ⟨A, hA', rfl⟩ := Subgroup.mem_map.mp hA
    have h := weierstrassTorsion_slash v A
    rw [labelVecMul_of_mem_Gamma v hA'] at h
    simpa [SpecialLinearGroup.mapGL, ← SL_slash] using h
  holo' := (mdifferentiable_and_isBoundedAtImInfty hv).1
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [weierstrassTorsion_slash]
    exact (mdifferentiable_and_isBoundedAtImInfty (labelVecMul_ne_zero hv γ)).2

/-- The function underlying `weierstrassTorsionMF N hv` is `weierstrassTorsion N v`. -/
@[simp]
theorem coe_weierstrassTorsionMF {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    ⇑(weierstrassTorsionMF N hv) = weierstrassTorsion N v := by
  ext τ
  rfl

end Form

section Coeff

/-- The coefficients of the expansion of `weierstrassTorsion N v` in powers of
`q_N = exp (2πiτ / N)`. Write `ζ = exp (2πi / N)` and `a₂ = (v 1).val`. The constant term is
`1 / 12 + ζ ^ a₂ / (1 - ζ ^ a₂) ^ 2` if `v 0 = 0` and `1 / 12` otherwise; for `r ≥ 1` the
coefficient is the sum over the divisors `d` of `r` of `r / d` times
`ζ ^ (a₂ (r / d))` if `d ≡ v 0`, plus `ζ ^ (-a₂ (r / d))` if `d ≡ -v 0`, minus `2` if `d ≡ 0`,
the congruences being modulo `N`. -/
@[expose] def weierstrassTorsionCoeff (N : ℕ) (v : Fin 2 → ZMod N) (r : ℕ) : ℂ :=
  if r = 0 then
    1 / 12 + if v 0 = 0 then
      cexp (2 * π * I / N) ^ (v 1).val / (1 - cexp (2 * π * I / N) ^ (v 1).val) ^ 2 else 0
  else
    ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
      ((if (d : ZMod N) = v 0 then cexp (2 * π * I / N) ^ ((v 1).val * (r / d)) else 0) +
        (if (d : ZMod N) = -v 0 then (cexp (2 * π * I / N))⁻¹ ^ ((v 1).val * (r / d))
          else 0) -
        if (d : ZMod N) = 0 then 2 else 0)

end Coeff

section QExpansion

variable {N : ℕ} [NeZero N]

private lemma norm_qN_lt_one (τ : ℍ) : ‖cexp (2 * π * I * τ / N)‖ < 1 := by
  have hpos : 0 < ((τ : ℂ) / N).im := by
    rw [div_natCast_im]
    exact div_pos τ.im_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have := UpperHalfPlane.norm_exp_two_pi_I_lt_one (UpperHalfPlane.mk ((τ : ℂ) / N) hpos)
  simpa [mul_div_assoc] using this

omit [NeZero N] in
private lemma norm_zetaN_pow (m : ℕ) : ‖cexp (2 * π * I / N) ^ m‖ = 1 := by
  have h : 2 * π * I / N = ((2 * π / N : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_pow, h, Complex.norm_exp_ofReal_mul_I, one_pow]

omit [NeZero N] in
private lemma norm_zetaN_inv_pow (m : ℕ) : ‖(cexp (2 * π * I / N))⁻¹ ^ m‖ = 1 := by
  rw [inv_pow, norm_inv, norm_zetaN_pow, inv_one]

/-- The summand of the divisor-sum expansion, indexed by `(d, k)` with `r = d k`. -/
private def qTerm (N : ℕ) (v : Fin 2 → ZMod N) (τ : ℍ) (d k : ℕ) : ℂ :=
  (k : ℂ) * ((if (d : ZMod N) = v 0 then cexp (2 * π * I / N) ^ ((v 1).val * k) else 0) +
      (if (d : ZMod N) = -v 0 then (cexp (2 * π * I / N))⁻¹ ^ ((v 1).val * k) else 0) -
      if (d : ZMod N) = 0 then 2 else 0) * cexp (2 * π * I * τ / N) ^ (d * k)

/-- The terms of the expansion with `d ≡ v 0`. -/
private def piece₁ (v : Fin 2 → ZMod N) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  if ((p.1 : ℕ) : ZMod N) = v 0 then
    ((p.2 : ℕ) : ℂ) * (cexp (2 * π * I / N) ^ ((v 1).val * (p.2 : ℕ)) *
      cexp (2 * π * I * τ / N) ^ ((p.1 : ℕ) * p.2))
  else 0

/-- The terms of the expansion with `d ≡ -v 0`. -/
private def piece₂ (v : Fin 2 → ZMod N) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  if ((p.1 : ℕ) : ZMod N) = -v 0 then
    ((p.2 : ℕ) : ℂ) * ((cexp (2 * π * I / N))⁻¹ ^ ((v 1).val * (p.2 : ℕ)) *
      cexp (2 * π * I * τ / N) ^ ((p.1 : ℕ) * p.2))
  else 0

/-- The terms of the expansion with `d ≡ 0`. -/
private def piece₃ (N : ℕ) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  if ((p.1 : ℕ) : ZMod N) = 0 then
    ((p.2 : ℕ) : ℂ) * cexp (2 * π * I * τ / N) ^ ((p.1 : ℕ) * p.2)
  else 0

omit [NeZero N] in
private lemma qTerm_eq (v : Fin 2 → ZMod N) (τ : ℍ) (p : ℕ+ × ℕ+) :
    qTerm N v τ p.1 p.2 = piece₁ v τ p + piece₂ v τ p - 2 * piece₃ N τ p := by
  simp only [qTerm, piece₁, piece₂, piece₃]
  split_ifs <;> ring

private lemma summable_bound (τ : ℍ) :
    Summable fun p : ℕ+ × ℕ+ ↦
      ((p.2 : ℕ) : ℝ) * ‖cexp (2 * π * I * τ / N)‖ ^ ((p.1 : ℕ) * p.2) := by
  have h := summable_prod_mul_pow (𝕜 := ℝ) 1 (r := ‖cexp (2 * π * I * τ / N)‖)
    (by rw [norm_norm]; exact norm_qN_lt_one τ)
  simpa only [pow_one] using h

private lemma summable_piece₁ (v : Fin 2 → ZMod N) (τ : ℍ) : Summable (piece₁ v τ) := by
  refine (summable_bound (N := N) τ).of_norm_bounded fun p ↦ ?_
  rw [piece₁]
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_zetaN_pow, one_mul, norm_pow]
  · rw [norm_zero]
    positivity

private lemma summable_piece₂ (v : Fin 2 → ZMod N) (τ : ℍ) : Summable (piece₂ v τ) := by
  refine (summable_bound (N := N) τ).of_norm_bounded fun p ↦ ?_
  rw [piece₂]
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_zetaN_inv_pow, one_mul, norm_pow]
  · rw [norm_zero]
    positivity

private lemma summable_piece₃ (τ : ℍ) : Summable (piece₃ N τ) := by
  refine (summable_bound (N := N) τ).of_norm_bounded fun p ↦ ?_
  rw [piece₃]
  split_ifs
  · rw [norm_mul, Complex.norm_natCast, norm_pow]
  · rw [norm_zero]
    positivity

/-- Sums over `ℕ+ × ℕ+` of families supported on `range g × ℕ+`, for injective `g`. -/
private lemma hasSum_comp_prodMap_iff {f : ℕ+ × ℕ+ → ℂ} {g : ℕ+ → ℕ+}
    (hg : Function.Injective g) (hf : ∀ p : ℕ+ × ℕ+, f p ≠ 0 → p.1 ∈ Set.range g) {a : ℂ} :
    HasSum (fun p : ℕ+ × ℕ+ ↦ f (g p.1, p.2)) a ↔ HasSum f a := by
  refine Function.Injective.hasSum_iff (g := Prod.map g id)
    (hg.prodMap Function.injective_id) fun p hp ↦ ?_
  by_contra h
  obtain ⟨d, hd⟩ := hf p h
  exact hp ⟨(d, p.2), by simp [hd]⟩

/-- `m ↦ m N + a` on positive integers. -/
private def addMulPNat (N a : ℕ) [NeZero N] (m : ℕ+) : ℕ+ :=
  ⟨m * N + a, Nat.add_pos_left (Nat.mul_pos m.pos (Nat.pos_of_ne_zero (NeZero.ne N))) a⟩

private lemma addMulPNat_injective (a : ℕ) : Function.Injective (addMulPNat N a) := by
  intro m m' h
  have h' : (m : ℕ) * N + a = m' * N + a := congrArg PNat.val h
  exact PNat.coe_injective
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne N)) (by omega))

private lemma mem_range_addMulPNat {a : ℕ} (ha : a < N) {d : ℕ+}
    (hd : ((d : ℕ) : ZMod N) = (a : ZMod N)) (hda : (d : ℕ) ≠ a) :
    d ∈ Set.range (addMulPNat N a) := by
  have hmod : (d : ℕ) % N = a := by
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp hd, Nat.mod_eq_of_lt ha]
  have hdiv := Nat.div_add_mod (d : ℕ) N
  have hpos : 0 < (d : ℕ) / N := by
    rcases Nat.eq_zero_or_pos ((d : ℕ) / N) with h | h
    · exfalso
      apply hda
      rw [h, mul_zero, zero_add, hmod] at hdiv
      exact hdiv.symm
    · exact h
  refine ⟨⟨(d : ℕ) / N, hpos⟩, PNat.eq ?_⟩
  change (d : ℕ) / N * N + a = d
  rw [mul_comm, ← hmod]
  exact hdiv

/-- `m ↦ m N - a` on positive integers, for `a < N`. -/
private def subMulPNat (N a : ℕ) (ha : a < N) (m : ℕ+) : ℕ+ :=
  ⟨m * N - a, Nat.sub_pos_of_lt (lt_of_lt_of_le ha (Nat.le_mul_of_pos_left N m.pos))⟩

private lemma subMulPNat_injective {a : ℕ} (ha : a < N) :
    Function.Injective (subMulPNat N a ha) := by
  intro m m' h
  have h' : (m : ℕ) * N - a = m' * N - a := congrArg PNat.val h
  have h1 : a ≤ (m : ℕ) * N := (lt_of_lt_of_le ha (Nat.le_mul_of_pos_left N m.pos)).le
  have h2 : a ≤ (m' : ℕ) * N := (lt_of_lt_of_le ha (Nat.le_mul_of_pos_left N m'.pos)).le
  exact PNat.coe_injective
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne N)) (by omega))

omit [NeZero N] in
private lemma mem_range_subMulPNat {a : ℕ} (ha : a < N) {d : ℕ+}
    (hd : ((d : ℕ) : ZMod N) = -(a : ZMod N)) : d ∈ Set.range (subMulPNat N a ha) := by
  have hdvd : N ∣ (d : ℕ) + a := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hd, neg_add_cancel]
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      have := d.pos
      omega
    · exact h
  refine ⟨⟨m, hm0⟩, PNat.eq ?_⟩
  change m * N - a = d
  rw [mul_comm, ← hm]
  omega

/-- The first part of the tail in `ModularForm.weierstrassP_qExpansion_package`. -/
private def tail₁ (N a₁ a₂ : ℕ) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  ((p.2 : ℕ) : ℂ) * (cexp (2 * π * I / N) ^ (a₂ * (p.2 : ℕ)) *
    cexp (2 * π * I * (τ : ℂ) / N) ^ (((p.1 : ℕ) * N + a₁) * (p.2 : ℕ)))

/-- The second part of the tail in `ModularForm.weierstrassP_qExpansion_package`. -/
private def tail₂ (N a₁ a₂ : ℕ) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  ((p.2 : ℕ) : ℂ) * ((cexp (2 * π * I / N))⁻¹ ^ (a₂ * (p.2 : ℕ)) *
    cexp (2 * π * I * (τ : ℂ) / N) ^ (((p.1 : ℕ) * N - a₁) * (p.2 : ℕ)))

/-- The third part of the tail in `ModularForm.weierstrassP_qExpansion_package`. -/
private def tail₃ (N : ℕ) (τ : ℍ) (p : ℕ+ × ℕ+) : ℂ :=
  ((p.2 : ℕ) : ℂ) * cexp (2 * π * I * (τ : ℂ) / N) ^ ((p.1 : ℕ) * N * (p.2 : ℕ))

private lemma piece₁_addMulPNat (v : Fin 2 → ZMod N) (τ : ℍ) (p : ℕ+ × ℕ+) :
    piece₁ v τ (addMulPNat N (v 0).val p.1, p.2) = tail₁ N (v 0).val (v 1).val τ p := by
  rw [piece₁, ite_eq_left (by simp [addMulPNat])]
  rfl

private lemma piece₂_subMulPNat (v : Fin 2 → ZMod N) (τ : ℍ) (p : ℕ+ × ℕ+) :
    piece₂ v τ (subMulPNat N (v 0).val (ZMod.val_lt _) p.1, p.2) =
      tail₂ N (v 0).val (v 1).val τ p := by
  have hle : (v 0).val ≤ (p.1 : ℕ) * N :=
    (lt_of_lt_of_le (ZMod.val_lt (v 0)) (Nat.le_mul_of_pos_left N p.1.pos)).le
  rw [piece₂, ite_eq_left (by simp [subMulPNat, Nat.cast_sub hle])]
  rfl

private lemma piece₃_addMulPNat (τ : ℍ) (p : ℕ+ × ℕ+) :
    piece₃ N τ (addMulPNat N 0 p.1, p.2) = tail₃ N τ p := by
  rw [piece₃, ite_eq_left (by simp [addMulPNat])]
  simp [tail₃, addMulPNat]

private lemma summable_tail₁ (v : Fin 2 → ZMod N) (τ : ℍ) :
    Summable (tail₁ N (v 0).val (v 1).val τ) :=
  ((summable_piece₁ v τ).comp_injective
    ((addMulPNat_injective _).prodMap Function.injective_id)).congr
    fun p ↦ piece₁_addMulPNat v τ p

private lemma summable_tail₂ (v : Fin 2 → ZMod N) (τ : ℍ) :
    Summable (tail₂ N (v 0).val (v 1).val τ) :=
  ((summable_piece₂ v τ).comp_injective
    ((subMulPNat_injective (ZMod.val_lt (v 0))).prodMap Function.injective_id)).congr
    fun p ↦ piece₂_subMulPNat v τ p

private lemma summable_tail₃ (τ : ℍ) : Summable (tail₃ N τ) :=
  ((summable_piece₃ τ).comp_injective
    ((addMulPNat_injective (N := N) 0).prodMap Function.injective_id)).congr
    fun p ↦ piece₃_addMulPNat τ p

private lemma hasSum_piece₂ (v : Fin 2 → ZMod N) (τ : ℍ) :
    HasSum (piece₂ v τ) (∑' p, tail₂ N (v 0).val (v 1).val τ p) := by
  refine (hasSum_comp_prodMap_iff (subMulPNat_injective (ZMod.val_lt (v 0))) ?_).mp ?_
  · intro p hp
    refine mem_range_subMulPNat _ ?_
    by_contra hc
    exact hp (by rw [piece₂, ite_eq_right (by rwa [ZMod.natCast_zmod_val] at hc)])
  · simp only [piece₂_subMulPNat]
    exact (summable_tail₂ v τ).hasSum

private lemma hasSum_piece₃ (τ : ℍ) : HasSum (piece₃ N τ) (∑' p, tail₃ N τ p) := by
  refine (hasSum_comp_prodMap_iff (addMulPNat_injective (N := N) 0) ?_).mp ?_
  · intro p hp
    refine mem_range_addMulPNat (Nat.pos_of_ne_zero (NeZero.ne N)) ?_ (PNat.ne_zero p.1)
    by_contra hc
    exact hp (by rw [piece₃, ite_eq_right (by rwa [Nat.cast_zero] at hc)])
  · simp only [piece₃_addMulPNat]
    exact (summable_tail₃ τ).hasSum

/-- `∑_{k ≥ 1} k X ^ k = X / (1 - X) ^ 2` for `‖X‖ < 1`, as a sum over positive integers. -/
private lemma hasSum_pnat_mul_geometric {X : ℂ} (hX : ‖X‖ < 1) :
    HasSum (fun k : ℕ+ ↦ ((k : ℕ) : ℂ) * X ^ (k : ℕ)) (X / (1 - X) ^ 2) := by
  refine (Function.Injective.hasSum_iff (f := fun n : ℕ ↦ (n : ℂ) * X ^ n) PNat.coe_injective
    fun n hn ↦ ?_).mpr (hasSum_coe_mul_geometric_of_norm_lt_one hX)
  obtain rfl : n = 0 := by
    by_contra h
    exact hn ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
  simp

private lemma hasSum_piece₁ (v : Fin 2 → ZMod N) (τ : ℍ) :
    HasSum (piece₁ v τ) ((∑' p, tail₁ N (v 0).val (v 1).val τ p) +
      if v 0 = 0 then 0 else
        cexp (2 * π * I / N) ^ (v 1).val * cexp (2 * π * I * τ / N) ^ (v 0).val /
          (1 - cexp (2 * π * I / N) ^ (v 1).val * cexp (2 * π * I * τ / N) ^ (v 0).val) ^ 2) := by
  have hT := (summable_tail₁ v τ).hasSum
  by_cases h0 : v 0 = 0
  · rw [ite_eq_left h0, add_zero]
    refine (hasSum_comp_prodMap_iff (addMulPNat_injective (N := N) (v 0).val) ?_).mp ?_
    · intro p hp
      refine mem_range_addMulPNat (ZMod.val_lt _) ?_ ?_
      · by_contra hc
        exact hp (by rw [piece₁, ite_eq_right (by rwa [ZMod.natCast_zmod_val] at hc)])
      · rw [h0, ZMod.val_zero]
        exact PNat.ne_zero p.1
    · simp only [piece₁_addMulPNat]
      exact hT
  · rw [ite_eq_right h0]
    have ha₁ : (v 0).val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero (v 0)).mp h)
    let d₀ : ℕ+ := ⟨(v 0).val, Nat.pos_of_ne_zero ha₁⟩
    set X := cexp (2 * π * I / N) ^ (v 1).val * cexp (2 * π * I * τ / N) ^ (v 0).val with hXdef
    have hX : ‖X‖ < 1 := by
      rw [hXdef, norm_mul, norm_zetaN_pow, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (norm_qN_lt_one τ) ha₁
    -- the terms with `d ≠ (v 0).val`
    have h₁ : HasSum (fun p : ℕ+ × ℕ+ ↦ if (p.1 : ℕ) = (v 0).val then 0 else piece₁ v τ p)
        (∑' p, tail₁ N (v 0).val (v 1).val τ p) := by
      refine (hasSum_comp_prodMap_iff (addMulPNat_injective (N := N) (v 0).val) ?_).mp ?_
      · intro p hp
        have hpa : (p.1 : ℕ) ≠ (v 0).val := fun h ↦ hp (by rw [ite_eq_left h])
        refine mem_range_addMulPNat (ZMod.val_lt _) ?_ hpa
        by_contra hc
        exact hp (by
          rw [ite_eq_right hpa, piece₁, ite_eq_right (by rwa [ZMod.natCast_zmod_val] at hc)])
      · have hne (m : ℕ+) : ((addMulPNat N (v 0).val m : ℕ+) : ℕ) ≠ (v 0).val := by
          change (m : ℕ) * N + (v 0).val ≠ (v 0).val
          have := Nat.mul_pos m.pos (Nat.pos_of_ne_zero (NeZero.ne N))
          omega
        simp only [hne, ite_false, piece₁_addMulPNat]
        exact hT
    -- the terms with `d = (v 0).val`
    have h₂ : HasSum (fun p : ℕ+ × ℕ+ ↦ if (p.1 : ℕ) = (v 0).val then piece₁ v τ p else 0)
        (X / (1 - X) ^ 2) := by
      refine (Function.Injective.hasSum_iff (g := fun k : ℕ+ ↦ (d₀, k))
        (fun k k' h ↦ congrArg Prod.snd h) fun p hp ↦ ?_).mp ?_
      · rw [ite_eq_right]
        intro h
        exact hp ⟨p.2, Prod.ext (PNat.eq h.symm) rfl⟩
      · have hd₀ : ((d₀ : ℕ+) : ℕ) = (v 0).val := rfl
        refine (hasSum_pnat_mul_geometric hX).congr_fun fun k ↦ ?_
        simp only [Function.comp_apply, hd₀, ite_true, piece₁, ZMod.natCast_zmod_val, hXdef,
          mul_pow, ← pow_mul]
    convert h₁.add h₂ using 1
    funext p
    by_cases hp : (p.1 : ℕ) = (v 0).val
    · rw [ite_eq_left hp, ite_eq_left hp, zero_add]
    · rw [ite_eq_right hp, ite_eq_right hp, add_zero]

/-- The tail of the closed form splits into its three parts. -/
private lemma tsum_tail (v : Fin 2 → ZMod N) (τ : ℍ) :
    (∑' p : ℕ+ × ℕ+, ((p.2 : ℕ) : ℂ) *
      (cexp (2 * π * I / N) ^ ((v 1).val * (p.2 : ℕ)) *
          cexp (2 * π * I * (τ : ℂ) / N) ^ (((p.1 : ℕ) * N + (v 0).val) * (p.2 : ℕ)) +
        (cexp (2 * π * I / N))⁻¹ ^ ((v 1).val * (p.2 : ℕ)) *
          cexp (2 * π * I * (τ : ℂ) / N) ^ (((p.1 : ℕ) * N - (v 0).val) * (p.2 : ℕ)) -
        2 * cexp (2 * π * I * (τ : ℂ) / N) ^ ((p.1 : ℕ) * N * (p.2 : ℕ)))) =
      (∑' p, tail₁ N (v 0).val (v 1).val τ p) + (∑' p, tail₂ N (v 0).val (v 1).val τ p) -
        2 * ∑' p, tail₃ N τ p := by
  refine ((((summable_tail₁ v τ).hasSum.add (summable_tail₂ v τ).hasSum).sub
    ((summable_tail₃ τ).hasSum.mul_left 2)).congr_fun fun p ↦ ?_).tsum_eq
  simp only [tail₁, tail₂, tail₃]
  ring

/-- Regrouping a summable family on `ℕ+ × ℕ+` along `r = d k`. -/
private lemma hasSum_divisorsAntidiagonal {F : ℕ → ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun p : ℕ+ × ℕ+ ↦ F p.1 p.2) S) :
    HasSum (fun r : ℕ+ ↦ ∑ x ∈ (r : ℕ).divisorsAntidiagonal, F x.1 x.2) S := by
  have h' := (sigmaAntidiagonalEquivProd.hasSum_iff).mpr h
  refine h'.sigma fun r ↦ ?_
  have h2 := hasSum_fintype (fun c : (r : ℕ).divisorsAntidiagonal ↦ F c.1.1 c.1.2)
  rw [Finset.sum_coe_sort (r : ℕ).divisorsAntidiagonal (fun x ↦ F x.1 x.2)] at h2
  exact h2

omit [NeZero N] in
private lemma sum_divisorsAntidiagonal_qTerm (v : Fin 2 → ZMod N) (τ : ℍ) (r : ℕ+) :
    ∑ x ∈ (r : ℕ).divisorsAntidiagonal, qTerm N v τ x.1 x.2 =
      weierstrassTorsionCoeff N v r * cexp (2 * π * I * τ / N) ^ (r : ℕ) := by
  rw [Nat.sum_divisorsAntidiagonal (fun d k ↦ qTerm N v τ d k), weierstrassTorsionCoeff,
    ite_eq_right (PNat.ne_zero r), Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [qTerm, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

variable (N) in
/-- **The `q`-expansion of the Weierstrass function at an `N`-torsion point.** For `N ≥ 1`, a
nonzero label `v : Fin 2 → ZMod N` and `τ` in the upper half-plane, the series
`∑_{r ≥ 0} weierstrassTorsionCoeff N v r * q_N ^ r` with `q_N = exp (2πiτ / N)` converges
(unconditionally) to `weierstrassTorsion N v τ`. -/
theorem hasSum_weierstrassTorsion_qExpansion {v : Fin 2 → ZMod N} (hv : v ≠ 0) (τ : ℍ) :
    HasSum (fun r : ℕ ↦ weierstrassTorsionCoeff N v r * cexp (2 * π * I * τ / N) ^ r)
      (weierstrassTorsion N v τ) := by
  obtain ⟨hclosed, -⟩ := ModularForm.weierstrassP_qExpansion_package.2.2.2.1 periodPairOfTau
    (fun _ ↦ ⟨rfl, rfl⟩) N (v 0).val (v 1).val (ZMod.val_lt _) (ZMod.val_lt _)
    (val_ne_zero_or_val_ne_zero hv)
  have h2πi : ((2 * π * I) ^ 2 : ℂ) ≠ 0 :=
    pow_ne_zero 2 (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hF : HasSum (fun p : ℕ+ × ℕ+ ↦ qTerm N v τ p.1 p.2)
      ((∑' p, tail₁ N (v 0).val (v 1).val τ p) +
        (if v 0 = 0 then 0 else
          cexp (2 * π * I / N) ^ (v 1).val * cexp (2 * π * I * τ / N) ^ (v 0).val /
            (1 - cexp (2 * π * I / N) ^ (v 1).val * cexp (2 * π * I * τ / N) ^ (v 0).val) ^ 2) +
        (∑' p, tail₂ N (v 0).val (v 1).val τ p) - 2 * ∑' p, tail₃ N τ p) :=
    (((hasSum_piece₁ v τ).add (hasSum_piece₂ v τ)).sub ((hasSum_piece₃ τ).mul_left 2)).congr_fun
      fun p ↦ qTerm_eq v τ p
  have hR := hasSum_divisorsAntidiagonal hF
  simp only [sum_divisorsAntidiagonal_qTerm] at hR
  rw [← hasSum_nat_add_iff' 1]
  have h3 := (Equiv.pnatEquivNat.symm.hasSum_iff).mpr hR
  convert h3 using 1
  · funext n
    simp [Nat.succPNat_coe]
  · rw [weierstrassTorsion_apply, hclosed τ, ← mul_assoc, inv_mul_cancel₀ h2πi, one_mul,
      tsum_tail]
    by_cases h0 : v 0 = 0
    · have ha : (v 0).val = 0 := by rw [h0, ZMod.val_zero]
      simp only [Finset.range_one, Finset.sum_singleton, weierstrassTorsionCoeff, ite_true,
        ite_eq_left h0, ha, pow_zero, mul_one]
      ring
    · simp only [Finset.range_one, Finset.sum_singleton, weierstrassTorsionCoeff, ite_true,
        ite_eq_right h0, pow_zero, mul_one]
      ring

variable (N) in
/-- For `N ≥ 1` and a nonzero label `v : Fin 2 → ZMod N`, the coefficients of the `q`-expansion
of width `N` at `i∞` of `weierstrassTorsionMF N hv` are `weierstrassTorsionCoeff N v`. -/
theorem coeff_qExpansion_weierstrassTorsionMF {v : Fin 2 → ZMod N} (hv : v ≠ 0) (r : ℕ) :
    (qExpansion N (weierstrassTorsionMF N hv)).coeff r = weierstrassTorsionCoeff N v r := by
  refine (ModularFormClass.qExpansion_coeff_unique
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) ?_ (fun τ ↦ ?_) r).symm
  · rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  · have h := hasSum_weierstrassTorsion_qExpansion N hv τ
    simpa [Function.Periodic.qParam, smul_eq_mul] using h

end QExpansion

end WLight
