/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # The function-field Gauss-character L-function over the field of three elements

For the character $a(1+bT)\mapsto\chi(a)\psi(b)$ modulo $T^2$ over $\mathbb F_3$, with
$\chi$ quadratic and $\psi$ the standard additive character, the function-field L-function is
the degree-one polynomial $1+G(\chi^{-1},\psi)\,3^{-s}$ in $3^{-s}$. This file states that
series through Mathlib's `gaussSum` and locates its zeros. -/

namespace MetaMathlibExt
open Complex Finset
private abbrev F := ZMod 3
private noncomputable abbrev χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
private noncomputable abbrev ψ := (ZMod.stdAddChar : AddChar F ℂ)
private lemma gauss_eq : gaussSum χ⁻¹ ψ = I * Real.sqrt 3 := by
  let z := ψ 1
  have H : z = -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
    change (ZMod.toCircle (1 : F) : ℂ) = _
    rw [ZMod.toCircle_apply, show (1 : F).val = 1 by decide]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * I * 1 / 3 = ↑(2 * (Real.pi / 3)) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_two_mul, Real.sin_two_mul,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have A : ψ 2 = z ^ 2 := by simpa [z, nsmul_eq_mul] using ψ.map_nsmul_eq_pow 2 1
  have h2 : quadraticChar F 2 = -1 := by decide
  have i2 : (2 : F)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have U : (Finset.univ : Finset F) = {0, 1, 2} := by decide
  rw [gaussSum, U, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [MulChar.inv_apply', MulChar.ringHomComp_apply, i2, h2, map_one, map_neg,
    MulChar.map_zero]
  rw [A]
  change 0 * ψ 0 + (1 * z + -1 * z ^ 2) = _
  rw [H]
  have S : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  simp [I_sq, S]
  ring

/-- **The Gauss-sum series $1+G(\chi^{-1},\psi)\,3^{-s}$ for the quadratic and standard additive
characters of $\mathbb F_3$ has simple lattice zeros.**
Let $\chi$ be the quadratic character of $\mathbb F_3$ with values in $\mathbb C$ and $\psi$ the
standard additive character $x\mapsto e^{2\pi i x/3}$ of $\mathbb F_3$, and put
$L(s)=1+G(\chi^{-1},\psi)\,3^{-s}$, where $G(\chi^{-1},\psi)=\sum_a\chi^{-1}(a)\psi(a)$ is the
Gauss sum. Then $G(\chi^{-1},\psi)=i\sqrt3$, $L(1)=1+i/\sqrt3$, the zeros of $L$ are exactly
$s=\tfrac12+\tfrac{2\pi i(k-1/4)}{\log 3}$ for $k\in\mathbb Z$, and at each zero $L$ has
derivative $\log 3$, so each zero is simple.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf),
§§1–2, pp. 1–3; [*Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Appendix A, p. 18. The explicit lattice, simplicity and special value are derived here. -/
public theorem three_element_gauss_lfunction_zero_lattice_and_value_at_one :
    let χ : MulChar (ZMod 3) ℂ := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    let ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
    let L (s : ℂ) := 1 + gaussSum χ⁻¹ ψ * (3 : ℂ) ^ (-s)
    gaussSum χ⁻¹ ψ = I * Real.sqrt 3 ∧ L 1 = 1 + I / Real.sqrt 3 ∧
    (∀ s, L s = 0 ↔ ∃ k : ℤ, s = 1 / 2 + 2 * Real.pi * I * (k - 1 / 4) / Real.log 3) ∧
    ∀ s, L s = 0 → HasDerivAt L (Real.log 3 : ℂ) s := by
  let r : ℂ := Real.sqrt 3
  let d : ℂ := Real.log 3
  have R : r ^ 2 = 3 := by
    dsimp [r]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have rn : r ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  have dn : d ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have log3 : Complex.log 3 = d := (ofReal_log (by norm_num : (0 : ℝ) ≤ 3)).symm
  have C : gaussSum χ⁻¹ ψ = I * r := gauss_eq
  let L (s : ℂ) := 1 + (I * r) * exp (-s * d)
  have LL (s : ℂ) : 1 + gaussSum χ⁻¹ ψ * (3 : ℂ) ^ (-s) = L s := by
    rw [C, cpow_def_of_ne_zero (by norm_num), log3]
    dsimp [L]
    ring_nf
  have phase : exp (d / 2 - Real.pi / 2 * I) = -I * r := by
    have T : exp (d / 2) = r := by
      change exp ((Real.log 3 : ℂ) / 2) = _
      rw [← ofReal_ofNat, ← ofReal_div, ← Real.log_sqrt (by norm_num),
        ← ofReal_exp, Real.exp_log (Real.sqrt_pos_of_pos (by norm_num))]
    rw [sub_eq_add_neg, exp_add, T, exp_neg, exp_pi_div_two_mul_I, inv_I]
    ring
  have root (s : ℂ) : L s = 0 ↔ exp (s * d) = -I * r := by
    dsimp [L]
    rw [neg_mul, exp_neg]
    constructor <;> intro h <;> field_simp at * <;> linear_combination h
  refine ⟨C, ?_, ?_, ?_⟩
  · change 1 + gaussSum χ⁻¹ ψ * (3 : ℂ) ^ (-(1 : ℂ)) = 1 + I / r
    rw [C, cpow_neg_one]
    field_simp
    linear_combination I * R
  · intro s
    change 1 + gaussSum χ⁻¹ ψ * _ = 0 ↔ _
    rw [LL, root, ← phase, exp_eq_exp_iff_exists_int]
    apply exists_congr
    intro k
    change s * d = _ ↔ s = 1 / 2 + 2 * Real.pi * I * ((k : ℂ) - 1 / 4) / d
    field_simp [dn]
    constructor
    · intro h
      linear_combination 4 * h
    · intro h
      linear_combination h / 4
  · intro s h
    change 1 + gaussSum χ⁻¹ ψ * _ = 0 at h
    rw [LL] at h
    have H : I * r * exp (-s * d) = -1 := by
      unfold L at h
      linear_combination h
    have deriv := ((((hasDerivAt_id s).neg.mul_const d).cexp.const_mul (I * r)).const_add 1)
    have E : (fun t : ℂ ↦ 1 + gaussSum χ⁻¹ ψ * (3 : ℂ) ^ (-t)) = L := funext LL
    change HasDerivAt (fun t : ℂ ↦ 1 + gaussSum χ⁻¹ ψ * (3 : ℂ) ^ (-t)) d s
    rw [E]
    have deq : d = I * r * (exp (-s * d) * (-1 * d)) := by linear_combination d * H
    rw [deq]
    exact deriv

end MetaMathlibExt
