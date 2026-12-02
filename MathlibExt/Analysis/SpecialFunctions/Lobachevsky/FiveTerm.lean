/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Lobachevsky.SignedTriangle

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# The five-term relation for the signed Lobachevsky triangle function

`MathlibExt.Complex.lobachevskyTriangle_five_term`: for `z ≠ 0` and `w ≠ 0`,
`L(1, z⁻¹, w⁻¹) - L(1, z, w) + L(0, z, w) - L(0, 1, w) + L(0, 1, z) = 0`, where
`L = Complex.lobachevskyTriangle` is the signed Lobachevsky triangle function; the cases
`z = 1`, `w = 1` and `w = z` are degenerate, with three vanishing terms. Since `L(0, 1, z)`
is the signed volume of the ideal tetrahedron with vertices `∞, 0, 1, z`, this is the cocycle (or
five-term) relation for signed volumes of ideal tetrahedra, written for the five points
`∞, 0, 1, z, w` after normalizing by similarities and by `x ↦ x⁻¹`.

## Proof

Fix `z` with `Im z > 0` and `Re z ≠ 1/2`, and write `R(w)` for the left-hand side without its
last term. Along a segment that avoids `0`, `1` and `z` and lies on none of the three lines through
two of them, `R` is continuous. Its derivative vanishes (`Complex.hasDerivAt_lobachevskyTriangle`)
except at finitely many times: at most one on each of these lines, and at most two where `1`, `z⁻¹`
and `w(t)⁻¹` are collinear (after inversion, the circle through `0`, `1` and `z`). So `R` is
constant on such segments, by the fundamental theorem of calculus off a countable set
(`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`). `R` is computed directly at
`1 - conj z`, which differs from `z` because `Re z ≠ 1/2`. Joining `w` to `1 - conj z` by two such
segments, through a point off every line through two of `0`, `1`, `z`, `w` and `1 - conj z`, gives
`R(w) = -L(0, 1, z)` for every `w ∉ {0, 1, z}`. The case `Re z = 1/2` follows by continuity in
`z`, the case `Im z = 0` likewise, and the case `Im z < 0` by complex conjugation.

ATLAS's Rogers dilogarithm five-term relation (`Real.rogersDilog_five_term`) is Abel's identity for
the real function `Real.rogersDilog x = Li₂(x) + ½ log x log (1 - x)` on `(0, 1)`. The relation here
is the corresponding identity for the Bloch–Wigner dilogarithm `D`, classically equal to
`L(0, 1, z)`, which vanishes on the real line; neither identity is a consequence of the other
without analytic continuation of the dilogarithm, and this file does not identify `L(0, 1, z)` with
`D(z)`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §10.4 (the Lobachevsky function and volumes of ideal tetrahedra).
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry II*,
  Springer, 2007, Section I.3 (the Bloch–Wigner function and its five-term relation).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Real
open scoped EuclideanGeometry Topology

namespace Complex

open MathlibExt.Complex (signedArea2)

private def fiveTermResidual (z w : ℂ) : ℝ :=
  lobachevskyTriangle 1 z⁻¹ w⁻¹ - lobachevskyTriangle 1 z w +
    lobachevskyTriangle 0 z w - lobachevskyTriangle 0 1 w

private theorem hasDerivAt_fiveTermResidual {z : ℂ} {x : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hx0 : x t ≠ 0) (hx1 : x t ≠ 1)
    (hxz : x t ≠ z) (hx : HasDerivAt x v t)
    (ha1 : signedArea2 1 z (x t) ≠ 0) (ha2 : signedArea2 0 z (x t) ≠ 0)
    (ha3 : signedArea2 0 1 (x t) ≠ 0)
    (ha4 : signedArea2 1 z⁻¹ (x t)⁻¹ ≠ 0) :
    HasDerivAt (fun s => fiveTermResidual z (x s)) 0 t := by
  have hy : HasDerivAt (fun s => (x s)⁻¹) (-v / (x t) ^ 2) t := hx.inv hx0
  have hI := hasDerivAt_lobachevskyTriangle (p := 1) (q := z⁻¹)
    (x := fun s => (x s)⁻¹) (v := -v / (x t) ^ 2) (t := t) hy ha4
  have hA := hasDerivAt_lobachevskyTriangle (p := 1) (q := z) (x := x) (v := v) (t := t) hx ha1
  have hB := hasDerivAt_lobachevskyTriangle (p := 0) (q := z) (x := x) (v := v) (t := t) hx ha2
  have hC := hasDerivAt_lobachevskyTriangle (p := 0) (q := 1) (x := x) (v := v) (t := t) hx ha3
  have eAI1 : (-v / (x t) ^ 2) / ((x t)⁻¹ - 1) =
      v / (x t - 1) - v / x t := by
    field_simp
    ring
  have eAIz : (-v / (x t) ^ 2) / ((x t)⁻¹ - z⁻¹) =
      v / (x t - z) - v / x t := by
    field_simp
    ring
  have hlI1 : Real.log ‖z⁻¹ - 1‖ = Real.log ‖1 - z‖ - Real.log ‖z‖ := by
    have hnorm : ‖z⁻¹ - 1‖ = ‖1 - z‖ / ‖z‖ := by
      have e : z⁻¹ - 1 = (1 - z) / z := by field_simp
      rw [e, norm_div]
    rw [hnorm, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr
      hz1.symm)).ne' (norm_pos_iff.mpr hz0).ne']
  have hlI2 : Real.log ‖(x t)⁻¹ - z⁻¹‖ =
      Real.log ‖x t - z‖ - Real.log ‖x t‖ - Real.log ‖z‖ := by
    have hnorm : ‖(x t)⁻¹ - z⁻¹‖ = ‖x t - z‖ / (‖x t‖ * ‖z‖) := by
      have e : (x t)⁻¹ - z⁻¹ = (z - x t) / (x t * z) := by field_simp
      rw [e, norm_div, norm_mul, norm_sub_rev (x t) z]
    rw [hnorm, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)).ne'
      (by positivity), Real.log_mul (norm_pos_iff.mpr hx0).ne'
        (norm_pos_iff.mpr hz0).ne']
    ring
  have hlI3 : Real.log ‖(x t)⁻¹ - 1‖ =
      Real.log ‖x t - 1‖ - Real.log ‖x t‖ := by
    have hnorm : ‖(x t)⁻¹ - 1‖ = ‖x t - 1‖ / ‖x t‖ := by
      have e : (x t)⁻¹ - 1 = (1 - x t) / x t := by field_simp
      rw [e, norm_div, norm_sub_rev (x t) 1]
    rw [hnorm, Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hx1)).ne'
      (norm_pos_iff.mpr hx0).ne']
  have hsum := ((hI.sub hA).add hB).sub hC
  unfold fiveTermResidual lobachevskyTriangle at hsum ⊢
  refine hsum.congr_deriv ?_
  rw [eAI1, eAIz, Complex.sub_im, Complex.sub_im, hlI1, hlI2, hlI3,
    norm_sub_rev z 1, sub_zero, sub_zero]
  simp only [sub_zero, norm_one, Real.log_one]
  ring

private theorem continuousAt_fiveTermResidual {z w0 : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) (hw0 : w0 ≠ 0) (hw1 : w0 ≠ 1) (hwz : w0 ≠ z) :
    ContinuousAt (fun w => fiveTermResidual z w) w0 := by
  have hzI1 : z⁻¹ ≠ 1 := by
    intro h
    apply hz1
    have h2 := congrArg Inv.inv h
    simpa using h2
  have hwI1 : w0⁻¹ ≠ 1 := by
    intro h
    apply hw1
    have h2 := congrArg Inv.inv h
    simpa using h2
  have hwIz : w0⁻¹ ≠ z⁻¹ := by
    intro h
    apply hwz
    have h2 := congrArg Inv.inv h
    simpa using h2
  have hI : ContinuousAt (fun w => lobachevskyTriangle 1 z⁻¹ w⁻¹) w0 :=
    (continuousAt_lobachevskyTriangle (a := 1) (b := z⁻¹) (c0 := w0⁻¹)
      hzI1 hwI1 hwIz).comp (continuousAt_id.inv₀ hw0)
  have hA := continuousAt_lobachevskyTriangle (a := 1) (b := z)
    (c0 := w0) hz1 hw1 hwz
  have hB := continuousAt_lobachevskyTriangle (a := 0) (b := z)
    (c0 := w0) hz0 hw0 hwz
  have hC := continuousAt_lobachevskyTriangle (a := 0) (b := 1)
    (c0 := w0) one_ne_zero hw0 hw1
  unfold fiveTermResidual
  exact ((hI.sub hA).add hB).sub hC

private theorem signedArea2_lineMap (p q w e : ℂ) (t : ℝ) :
    signedArea2 p q (AffineMap.lineMap w e t) =
      (1 - t) * signedArea2 p q w + t * signedArea2 p q e := by
  rw [AffineMap.lineMap_apply_module]
  simp only [signedArea2, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im]
  ring

private theorem signedArea2_one_inv (z y : ℂ) (hz : z ≠ 0) (hy : y ≠ 0) :
    signedArea2 1 z⁻¹ y⁻¹ =
      - (z.im * (Complex.normSq y - y.re) +
          (z.re - Complex.normSq z) * y.im) /
        (Complex.normSq z * Complex.normSq y) := by
  have hz2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    have h := (Complex.normSq_pos.mpr hz).ne'
    rw [Complex.normSq_apply] at h
    simpa [pow_two] using h
  have hy2 : y.re ^ 2 + y.im ^ 2 ≠ 0 := by
    have h := (Complex.normSq_pos.mpr hy).ne'
    rw [Complex.normSq_apply] at h
    simpa [pow_two] using h
  simp only [signedArea2, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  field_simp [hz2, hy2]
  ring

private theorem exists_finset_signedArea2_inv_lineMap {z w e : ℂ}
    (hz : 0 < z.im) (hwe : w ≠ e) :
    ∃ S : Finset ℝ, ∀ t : ℝ, AffineMap.lineMap w e t ≠ 0 →
      signedArea2 1 z⁻¹ (AffineMap.lineMap w e t)⁻¹ = 0 → t ∈ S := by
  classical
  set d : ℂ := e - w with hd
  set K : ℝ := (Complex.normSq z - z.re) / z.im with hK
  obtain ⟨A, B, C, hA, hEq⟩ : ∃ A B C : ℝ, A ≠ 0 ∧ ∀ t : ℝ,
      Complex.normSq (AffineMap.lineMap w e t) -
          (AffineMap.lineMap w e t).re -
          K * (AffineMap.lineMap w e t).im =
        A * t ^ 2 + B * t + C := by
    refine ⟨Complex.normSq d,
      2 * (w.re * d.re + w.im * d.im) - d.re - K * d.im,
      Complex.normSq w - w.re - K * w.im, ?_, ?_⟩
    · exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hwe))).ne'
    · intro t
      have hγ : AffineMap.lineMap w e t = w + t • d := by
        rw [AffineMap.lineMap_apply_module', ← hd, add_comm]
      rw [hγ]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im]
      ring
  set p : Polynomial ℝ :=
    Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C C with hp
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hA
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 2) hp0
    simpa [hp] using hcoeff
  refine ⟨(Polynomial.finite_setOfPred_isRoot hp0).toFinset, ?_⟩
  intro t ht0 htarea
  have hF : Complex.normSq (AffineMap.lineMap w e t) -
        (AffineMap.lineMap w e t).re -
        K * (AffineMap.lineMap w e t).im = 0 := by
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      simp at hz
    have hnum : z.im * (Complex.normSq (AffineMap.lineMap w e t) -
          (AffineMap.lineMap w e t).re) +
        (z.re - Complex.normSq z) * (AffineMap.lineMap w e t).im = 0 := by
      have h := signedArea2_one_inv z (AffineMap.lineMap w e t) hz0 ht0
      rw [htarea] at h
      have hden : Complex.normSq z * Complex.normSq (AffineMap.lineMap w e t) ≠ 0 :=
        mul_ne_zero (Complex.normSq_pos.mpr hz0).ne'
          (Complex.normSq_pos.mpr ht0).ne'
      have h2 : - (z.im * (Complex.normSq (AffineMap.lineMap w e t) -
            (AffineMap.lineMap w e t).re) +
          (z.re - Complex.normSq z) * (AffineMap.lineMap w e t).im) = 0 := by
        rcases div_eq_zero_iff.mp h.symm with h3 | h3
        · exact h3
        · exact absurd h3 hden
      exact neg_eq_zero.mp h2
    have hKz : (z.re - Complex.normSq z) = -z.im * K := by
      rw [hK]
      field_simp
      ring
    have h4 : z.im * (Complex.normSq (AffineMap.lineMap w e t) -
          (AffineMap.lineMap w e t).re -
          K * (AffineMap.lineMap w e t).im) = 0 := by
      rw [← hnum]
      rw [hKz]
      ring
    exact (mul_eq_zero.mp h4).resolve_left (ne_of_gt hz)
  have hroot : p.IsRoot t := by
    change Polynomial.eval t p = 0
    rw [hp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [← hEq t, hF]
  exact (Set.Finite.mem_toFinset _).2 hroot

private theorem fiveTermResidual_lineMap_eq {z w e : ℂ} (hz : 0 < z.im)
    (hwe : w ≠ e)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap w e t ≠ 0 ∧
      AffineMap.lineMap w e t ≠ 1 ∧ AffineMap.lineMap w e t ≠ z)
    (hline1 : ¬ (signedArea2 1 z w = 0 ∧ signedArea2 1 z e = 0))
    (hline2 : ¬ (signedArea2 0 z w = 0 ∧ signedArea2 0 z e = 0))
    (hline3 : ¬ (signedArea2 0 1 w = 0 ∧ signedArea2 0 1 e = 0)) :
    fiveTermResidual z w = fiveTermResidual z e := by
  classical
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at hz
  obtain ⟨S4, hS4⟩ := exists_finset_signedArea2_inv_lineMap hz hwe
  have hroot1 : ∀ t : ℝ, signedArea2 1 z (AffineMap.lineMap w e t) = 0 →
      t = signedArea2 1 z w / (signedArea2 1 z w - signedArea2 1 z e) := by
    intro t ht
    by_cases hden : signedArea2 1 z w - signedArea2 1 z e = 0
    · exfalso
      apply hline1
      have hAe : signedArea2 1 z e = signedArea2 1 z w := by linarith
      have hAw : signedArea2 1 z w = 0 := by
        rw [signedArea2_lineMap, hAe] at ht
        ring_nf at ht
        exact ht
      exact ⟨hAw, by rw [hAe, hAw]⟩
    · have h := ht
      rw [signedArea2_lineMap] at h
      field_simp
      linarith
  have hroot2 : ∀ t : ℝ, signedArea2 0 z (AffineMap.lineMap w e t) = 0 →
      t = signedArea2 0 z w / (signedArea2 0 z w - signedArea2 0 z e) := by
    intro t ht
    by_cases hden : signedArea2 0 z w - signedArea2 0 z e = 0
    · exfalso
      apply hline2
      have hAe : signedArea2 0 z e = signedArea2 0 z w := by linarith
      have hAw : signedArea2 0 z w = 0 := by
        rw [signedArea2_lineMap, hAe] at ht
        ring_nf at ht
        exact ht
      exact ⟨hAw, by rw [hAe, hAw]⟩
    · have h := ht
      rw [signedArea2_lineMap] at h
      field_simp
      linarith
  have hroot3 : ∀ t : ℝ, signedArea2 0 1 (AffineMap.lineMap w e t) = 0 →
      t = signedArea2 0 1 w / (signedArea2 0 1 w - signedArea2 0 1 e) := by
    intro t ht
    by_cases hden : signedArea2 0 1 w - signedArea2 0 1 e = 0
    · exfalso
      apply hline3
      have hAe : signedArea2 0 1 e = signedArea2 0 1 w := by linarith
      have hAw : signedArea2 0 1 w = 0 := by
        rw [signedArea2_lineMap, hAe] at ht
        ring_nf at ht
        exact ht
      exact ⟨hAw, by rw [hAe, hAw]⟩
    · have h := ht
      rw [signedArea2_lineMap] at h
      field_simp
      linarith
  set E : Set ℝ := {signedArea2 1 z w /
        (signedArea2 1 z w - signedArea2 1 z e)} ∪
      {signedArea2 0 z w / (signedArea2 0 z w - signedArea2 0 z e)} ∪
      {signedArea2 0 1 w / (signedArea2 0 1 w - signedArea2 0 1 e)} ∪
      (S4 : Set ℝ) with hEdef
  have hEfin : (E ∩ Set.Ioo (0 : ℝ) 1).Finite := by
    have hfin : E.Finite := by
      rw [hEdef]
      exact (((Set.finite_singleton _).union (Set.finite_singleton _)).union
        (Set.finite_singleton _)).union S4.finite_toSet
    exact hfin.subset Set.inter_subset_left
  have hcont : ContinuousOn
      (fun t => fiveTermResidual z (AffineMap.lineMap w e t))
      (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((continuousAt_fiveTermResidual hz0 hz1 (hseg t ht).1
      (hseg t ht).2.1 (hseg t ht).2.2).comp
      AffineMap.hasDerivAt_lineMap.continuousAt).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ E →
      HasDerivAt (fun s => fiveTermResidual z (AffineMap.lineMap w e s)) 0 t := by
    intro t ht htE
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have ha1 : signedArea2 1 z (AffineMap.lineMap w e t) ≠ 0 := by
      intro h
      apply htE
      simp only [hEdef, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe]
      exact Or.inl (Or.inl (Or.inl (hroot1 t h)))
    have ha2 : signedArea2 0 z (AffineMap.lineMap w e t) ≠ 0 := by
      intro h
      apply htE
      simp only [hEdef, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe]
      exact Or.inl (Or.inl (Or.inr (hroot2 t h)))
    have ha3 : signedArea2 0 1 (AffineMap.lineMap w e t) ≠ 0 := by
      intro h
      apply htE
      simp only [hEdef, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe]
      exact Or.inl (Or.inr (hroot3 t h))
    have hx0 : AffineMap.lineMap w e t ≠ 0 := by
      intro h
      apply ha3
      rw [h]
      simp [signedArea2]
    have hx1 : AffineMap.lineMap w e t ≠ 1 := by
      intro h
      apply ha3
      rw [h]
      simp [signedArea2]
    have hxz : AffineMap.lineMap w e t ≠ z := by
      intro h
      apply ha2
      rw [h]
      simp only [signedArea2, Complex.zero_re, Complex.zero_im, Complex.sub_re,
        Complex.sub_im]
      ring
    have ha4 : signedArea2 1 z⁻¹ (AffineMap.lineMap w e t)⁻¹ ≠ 0 := by
      intro h
      apply htE
      simp only [hEdef, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe]
      exact Or.inr (hS4 t hx0 h)
    exact hasDerivAt_fiveTermResidual hz0 hz1 hx0 hx1 hxz
      AffineMap.hasDerivAt_lineMap ha1 ha2 ha3 ha4
  have hconst := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (f := fun t => fiveTermResidual z (AffineMap.lineMap w e t)) (f' := fun _ => (0 : ℝ))
    zero_le_one hEfin.countable hcont (fun t ht => hderiv t ht.1 fun htE => ht.2 ⟨htE, ht.1⟩)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at hconst
  linarith

private theorem signedArea2_self_right (a b : ℂ) : signedArea2 a b b = 0 := by
  simp only [signedArea2, Complex.sub_re, Complex.sub_im]
  ring

private theorem signedArea2_self_left (a b : ℂ) : signedArea2 a b a = 0 := by
  simp only [signedArea2, Complex.sub_re, Complex.sub_im]
  ring

private theorem signedArea2_translate (a b x : ℂ) :
    signedArea2 a b x = signedArea2 0 (b - a) (x - a) := by
  simp only [signedArea2, Complex.sub_re, Complex.sub_im, Complex.zero_re,
    Complex.zero_im]
  ring

private theorem signedArea2_zero_smul_sub (v a d : ℂ) (r : ℝ) :
    signedArea2 0 v (r • d - a) =
      r * signedArea2 0 v d - signedArea2 0 v a := by
  simp only [signedArea2, Complex.sub_re, Complex.sub_im, Complex.zero_re,
    Complex.zero_im, Complex.smul_re, Complex.smul_im]
  ring

private theorem lobachevskyTriangle_one_sub_star (a b c : ℂ) :
    lobachevskyTriangle (1 - starRingEnd ℂ a) (1 - starRingEnd ℂ b)
        (1 - starRingEnd ℂ c) = -lobachevskyTriangle a b c := by
  have hsim := lobachevskyTriangle_similarity (-1) 1 (starRingEnd ℂ a)
    (starRingEnd ℂ b) (starRingEnd ℂ c) (by norm_num)
  have hconj := lobachevskyTriangle_conj a b c
  have e : ∀ x : ℂ, (-1 : ℂ) * x + 1 = 1 - x := fun x => by ring
  simp only [e] at hsim
  exact hsim.trans hconj

private theorem fiveTermResidual_at_one_sub_star {z : ℂ} (hz : 0 < z.im) :
    fiveTermResidual z (1 - starRingEnd ℂ z) =
      -lobachevskyTriangle 0 1 z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at hz
  set w0 : ℂ := 1 - starRingEnd ℂ z with hw0
  have hw00 : w0 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [hw0] at him
    linarith
  have hratio : w0⁻¹ - 1 =
      ((Complex.normSq z / Complex.normSq (1 - z) : ℝ) : ℂ) * (z⁻¹ - 1) := by
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hconj1 : starRingEnd ℂ (1 - z) = w0 := by simp [hw0]
    have e1 : w0⁻¹ - 1 = (starRingEnd ℂ z) / w0 := by
      rw [eq_div_iff hw00, sub_mul, inv_mul_cancel₀ hw00]
      rw [hw0]
      ring
    have e2 : z⁻¹ - 1 = (1 - z) / z := by
      rw [eq_div_iff hz0, sub_mul, inv_mul_cancel₀ hz0]
      ring
    rw [e1, e2, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self (z := (1 - z)), hconj1]
    field_simp [hz0, h1z, hw00]
  have harea : signedArea2 1 z⁻¹ w0⁻¹ = 0 := by
    have h2 : w0⁻¹ - 1 =
        ((Complex.normSq z / Complex.normSq (1 - z) : ℝ) : ℂ) * (z⁻¹ - 1) :=
      hratio
    simp only [signedArea2]
    rw [h2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  have hI : lobachevskyTriangle 1 z⁻¹ w0⁻¹ = 0 :=
    lobachevskyTriangle_eq_zero_of_signedArea2_eq_zero harea
  have hφw0 : 1 - starRingEnd ℂ w0 = z := by simp [hw0]
  have hbaseφ : lobachevskyTriangle 1 0 w0 = -lobachevskyTriangle 0 1 z := by
    have h := lobachevskyTriangle_one_sub_star 0 1 z
    simpa [hw0] using h
  have hbase : lobachevskyTriangle 0 1 w0 = lobachevskyTriangle 0 1 z := by
    have hcyc := lobachevskyTriangle_cyclic (1 : ℂ) 0 w0
    have hswap := lobachevskyTriangle_swap (0 : ℂ) 1 w0
    linarith
  have hmidφ : lobachevskyTriangle 1 w0 z = -lobachevskyTriangle 0 z w0 := by
    have h := lobachevskyTriangle_one_sub_star 0 z w0
    simpa [hw0, hφw0] using h
  have hmid : lobachevskyTriangle 0 z w0 = lobachevskyTriangle 1 z w0 := by
    have hswap := lobachevskyTriangle_swap (1 : ℂ) z w0
    linarith
  unfold fiveTermResidual
  rw [hI, hmid, hbase]
  ring

private theorem exists_not_collinear_of_finset (s : Finset ℂ) :
    ∃ q : ℂ, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → signedArea2 a b q ≠ 0 := by
  classical
  set pairs : Finset (ℂ × ℂ) := (s ×ˢ s).filter (fun p => p.1 ≠ p.2) with hpairs
  set badK : Finset ℝ := pairs.image (fun p => (p.2 - p.1).im / (p.2 - p.1).re)
    with hbadK
  obtain ⟨k, hk⟩ := badK.exists_notMem
  set d : ℂ := 1 + (k : ℂ) * Complex.I with hd
  have hcoef : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → signedArea2 0 d (b - a) ≠ 0 := by
    intro a ha b hb hab
    have hv : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hformula : signedArea2 0 d (b - a) = (b - a).im - k * (b - a).re := by
      simp only [signedArea2, hd, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [hformula]
    intro h
    rcases eq_or_ne (b - a).re 0 with hre | hre
    · have him : (b - a).im ≠ 0 := by
        intro him0
        apply hv
        apply Complex.ext <;> simp [hre, him0]
      rw [hre, mul_zero, sub_zero] at h
      exact him h
    · apply hk
      have hk_eq : k = (b - a).im / (b - a).re := by
        field_simp
        linarith
      rw [hk_eq]
      apply Finset.mem_image.mpr
      refine ⟨(a, b), ?_, rfl⟩
      simp [hpairs, ha, hb, hab]
  set badS : Finset ℝ := pairs.image
    (fun p => signedArea2 0 (p.2 - p.1) p.1 / signedArea2 0 (p.2 - p.1) d)
    with hbadS
  obtain ⟨r, hr⟩ := (badS ∪ {0}).exists_notMem
  refine ⟨r • d, ?_⟩
  intro a ha b hb hab harea
  apply hr
  have hC : signedArea2 0 (b - a) d ≠ 0 := by
    have h1 := hcoef a ha b hb hab
    intro hC0
    apply h1
    have hswap : signedArea2 0 d (b - a) = -signedArea2 0 (b - a) d := by
      simp only [signedArea2, Complex.zero_re, Complex.zero_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [hswap, hC0, neg_zero]
  have hEq : r * signedArea2 0 (b - a) d = signedArea2 0 (b - a) a := by
    have h1 : signedArea2 a b (r • d) = 0 := harea
    rw [signedArea2_translate, signedArea2_zero_smul_sub] at h1
    linarith
  have hr_eq : r = signedArea2 0 (b - a) a / signedArea2 0 (b - a) d := by
    field_simp
    linarith
  rw [hr_eq]
  apply Finset.mem_union.mpr
  left
  apply Finset.mem_image.mpr
  refine ⟨(a, b), ?_, rfl⟩
  simp [hpairs, ha, hb, hab]

private theorem fiveTermResidual_eq_neg_of_re_ne {z w : ℂ} (hz : 0 < z.im)
    (hre : z.re ≠ 1 / 2) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwz : w ≠ z) :
    fiveTermResidual z w = -lobachevskyTriangle 0 1 z := by
  classical
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at hz
  set e0 : ℂ := 1 - starRingEnd ℂ z with he0
  have he00 : e0 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [he0] at him
    linarith
  have he01 : e0 ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [he0] at him
    linarith
  have he0z : e0 ≠ z := by
    intro h
    apply hre
    have hre' := congrArg Complex.re h
    simp [he0] at hre'
    linarith
  have he0im : e0.im = z.im := by simp [he0]
  have he0re : e0.re = 1 - z.re := by simp [he0]
  have hae01 : signedArea2 0 1 e0 ≠ 0 := by
    have h : signedArea2 0 1 e0 = z.im := by
      simp [signedArea2, he0im]
    rw [h]
    exact ne_of_gt hz
  have hae0z : signedArea2 0 z e0 ≠ 0 := by
    have h : signedArea2 0 z e0 = z.im * (2 * z.re - 1) := by
      simp only [signedArea2, Complex.zero_re, Complex.zero_im,
        Complex.sub_re, Complex.sub_im]
      rw [he0im, he0re]
      ring
    rw [h]
    exact mul_ne_zero (ne_of_gt hz) (by
      intro hcon
      apply hre
      linarith)
  have hae1z : signedArea2 1 z e0 ≠ 0 := by
    have h : signedArea2 1 z e0 = z.im * (2 * z.re - 1) := by
      simp only [signedArea2, Complex.one_re, Complex.one_im,
        Complex.sub_re, Complex.sub_im]
      rw [he0im, he0re]
      simp
      ring
    rw [h]
    exact mul_ne_zero (ne_of_gt hz) (by
      intro hcon
      apply hre
      linarith)
  have hend : fiveTermResidual z e0 = -lobachevskyTriangle 0 1 z := by
    have h := fiveTermResidual_at_one_sub_star hz
    rw [← he0] at h
    exact h
  by_cases hww0 : w = e0
  · rw [hww0]
    exact hend
  · obtain ⟨q, hq⟩ := exists_not_collinear_of_finset ({0, 1, z, w, e0} : Finset ℂ)
    have hqw : q ≠ w := by
      intro h
      have harea := hq (0 : ℂ) (by simp) w (by simp) hw0.symm
      rw [h] at harea
      exact harea (signedArea2_self_right 0 w)
    have hqe0 : q ≠ e0 := by
      intro h
      have harea := hq (0 : ℂ) (by simp) e0 (by simp) he00.symm
      rw [h] at harea
      exact harea (signedArea2_self_right 0 e0)
    have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        AffineMap.lineMap w q t ≠ 0 ∧ AffineMap.lineMap w q t ≠ 1 ∧
          AffineMap.lineMap w q t ≠ z := by
      intro t ht
      have key : ∀ r : ℂ, (r = 0 ∨ r = 1 ∨ r = z) →
          AffineMap.lineMap w q t ≠ r := by
        intro r hr hEq
        rcases hr with h | h | h <;> rw [h] at hEq
        · have harea := hq (0 : ℂ) (by simp) w (by simp) hw0.symm
          have h0 : signedArea2 0 w (AffineMap.lineMap w q t) = 0 := by
            rw [hEq]
            exact signedArea2_self_left 0 w
          rw [signedArea2_lineMap, signedArea2_self_right] at h0
          have ht0 : t = 0 := by
            have h2 : t * signedArea2 0 w q = 0 := by simpa using h0
            exact (mul_eq_zero.mp h2).resolve_right harea
          rw [ht0, AffineMap.lineMap_apply_zero] at hEq
          exact hw0 hEq
        · have harea := hq (1 : ℂ) (by simp) w (by simp) hw1.symm
          have h0 : signedArea2 1 w (AffineMap.lineMap w q t) = 0 := by
            rw [hEq]
            exact signedArea2_self_left 1 w
          rw [signedArea2_lineMap, signedArea2_self_right] at h0
          have ht0 : t = 0 := by
            have h2 : t * signedArea2 1 w q = 0 := by simpa using h0
            exact (mul_eq_zero.mp h2).resolve_right harea
          rw [ht0, AffineMap.lineMap_apply_zero] at hEq
          exact hw1 hEq
        · have harea := hq z (by simp) w (by simp) hwz.symm
          have h0 : signedArea2 z w (AffineMap.lineMap w q t) = 0 := by
            rw [hEq]
            exact signedArea2_self_left z w
          rw [signedArea2_lineMap, signedArea2_self_right] at h0
          have ht0 : t = 0 := by
            have h2 : t * signedArea2 z w q = 0 := by simpa using h0
            exact (mul_eq_zero.mp h2).resolve_right harea
          rw [ht0, AffineMap.lineMap_apply_zero] at hEq
          exact hwz hEq
      exact ⟨key 0 (Or.inl rfl), key 1 (Or.inr (Or.inl rfl)),
        key z (Or.inr (Or.inr rfl))⟩
    have hseg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        AffineMap.lineMap q e0 t ≠ 0 ∧ AffineMap.lineMap q e0 t ≠ 1 ∧
          AffineMap.lineMap q e0 t ≠ z := by
      intro t ht
      have key : ∀ r : ℂ, (r = 0 ∨ r = 1 ∨ r = z) →
          AffineMap.lineMap q e0 t ≠ r := by
        intro r hr hEq
        rcases hr with h | h | h <;> rw [h] at hEq
        · have harea := hq (0 : ℂ) (by simp) e0 (by simp) he00.symm
          have h0 : signedArea2 0 e0 (AffineMap.lineMap q e0 t) = 0 := by
            rw [hEq]
            exact signedArea2_self_left 0 e0
          rw [signedArea2_lineMap, signedArea2_self_right] at h0
          have ht1 : t = 1 := by
            have h2 : (1 - t) * signedArea2 0 e0 q = 0 := by simpa using h0
            have h3 : (1 : ℝ) - t = 0 :=
              (mul_eq_zero.mp h2).resolve_right harea
            linarith
          rw [ht1, AffineMap.lineMap_apply_one] at hEq
          exact he00 hEq
        · have harea := hq (1 : ℂ) (by simp) e0 (by simp) he01.symm
          have h0 : signedArea2 1 e0 (AffineMap.lineMap q e0 t) = 0 := by
            rw [hEq]
            exact signedArea2_self_left 1 e0
          rw [signedArea2_lineMap, signedArea2_self_right] at h0
          have ht1 : t = 1 := by
            have h2 : (1 - t) * signedArea2 1 e0 q = 0 := by simpa using h0
            have h3 : (1 : ℝ) - t = 0 :=
              (mul_eq_zero.mp h2).resolve_right harea
            linarith
          rw [ht1, AffineMap.lineMap_apply_one] at hEq
          exact he01 hEq
        · have harea := hq z (by simp) e0 (by simp) he0z.symm
          have h0 : signedArea2 z e0 (AffineMap.lineMap q e0 t) = 0 := by
            rw [hEq]
            exact signedArea2_self_left z e0
          rw [signedArea2_lineMap, signedArea2_self_right] at h0
          have ht1 : t = 1 := by
            have h2 : (1 - t) * signedArea2 z e0 q = 0 := by simpa using h0
            have h3 : (1 : ℝ) - t = 0 :=
              (mul_eq_zero.mp h2).resolve_right harea
            linarith
          rw [ht1, AffineMap.lineMap_apply_one] at hEq
          exact he0z hEq
      exact ⟨key 0 (Or.inl rfl), key 1 (Or.inr (Or.inl rfl)),
        key z (Or.inr (Or.inr rfl))⟩
    have hleg1 := fiveTermResidual_lineMap_eq hz hqw.symm hseg1
      (fun h => (hq (1 : ℂ) (by simp) z (by simp) hz1.symm) h.2)
      (fun h => (hq (0 : ℂ) (by simp) z (by simp) hz0.symm) h.2)
      (fun h => (hq (0 : ℂ) (by simp) (1 : ℂ) (by simp) zero_ne_one) h.2)
    have hleg2 := fiveTermResidual_lineMap_eq hz hqe0 hseg2
      (fun h => hae1z h.2) (fun h => hae0z h.2) (fun h => hae01 h.2)
    exact hleg1.trans (hleg2.trans hend)

private theorem continuousAt_fiveTermResidual_in_z {z w : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwz : w ≠ z) :
    ContinuousAt (fun ζ => fiveTermResidual ζ w) z := by
  have hzI1 : z⁻¹ ≠ 1 := by
    intro h
    apply hz1
    have h2 := congrArg Inv.inv h
    simpa using h2
  have hwI1 : w⁻¹ ≠ 1 := by
    intro h
    apply hw1
    have h2 := congrArg Inv.inv h
    simpa using h2
  have hzIw : z⁻¹ ≠ w⁻¹ := by
    intro h
    apply hwz
    have h2 := congrArg Inv.inv h
    simp only [inv_inv] at h2
    exact h2.symm
  have eI : ∀ ζ : ℂ, lobachevskyTriangle 1 ζ⁻¹ w⁻¹ =
      lobachevskyTriangle w⁻¹ 1 ζ⁻¹ := fun ζ =>
    ((lobachevskyTriangle_cyclic (1 : ℂ) ζ⁻¹ w⁻¹).symm).trans
      ((lobachevskyTriangle_cyclic ζ⁻¹ w⁻¹ (1 : ℂ)).symm)
  have eA : ∀ ζ : ℂ, lobachevskyTriangle 1 ζ w =
      lobachevskyTriangle w 1 ζ := fun ζ =>
    ((lobachevskyTriangle_cyclic (1 : ℂ) ζ w).symm).trans
      ((lobachevskyTriangle_cyclic ζ w (1 : ℂ)).symm)
  have eB : ∀ ζ : ℂ, lobachevskyTriangle 0 ζ w =
      lobachevskyTriangle w 0 ζ := fun ζ =>
    ((lobachevskyTriangle_cyclic (0 : ℂ) ζ w).symm).trans
      ((lobachevskyTriangle_cyclic ζ w (0 : ℂ)).symm)
  have hI : ContinuousAt (fun ζ => lobachevskyTriangle 1 ζ⁻¹ w⁻¹) z :=
    ((continuousAt_lobachevskyTriangle (a := w⁻¹) (b := 1) (c0 := z⁻¹)
      hwI1.symm hzIw hzI1).comp (continuousAt_id.inv₀ hz0)).congr
        (Filter.Eventually.of_forall fun ζ => (eI ζ).symm)
  have hA : ContinuousAt (fun ζ => lobachevskyTriangle 1 ζ w) z :=
    ((continuousAt_lobachevskyTriangle (a := w) (b := 1) (c0 := z)
      hw1.symm hwz.symm hz1)).congr
        (Filter.Eventually.of_forall fun ζ => (eA ζ).symm)
  have hB : ContinuousAt (fun ζ => lobachevskyTriangle 0 ζ w) z :=
    ((continuousAt_lobachevskyTriangle (a := w) (b := 0) (c0 := z)
      hw0.symm hwz.symm hz0)).congr
        (Filter.Eventually.of_forall fun ζ => (eB ζ).symm)
  have hC : ContinuousAt (fun _ζ : ℂ => lobachevskyTriangle 0 1 w) z :=
    continuousAt_const
  unfold fiveTermResidual
  exact ((hI.sub hA).add hB).sub hC

private theorem fiveTermResidual_eq_neg_of_im_pos {z w : ℂ} (hz : 0 < z.im)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwz : w ≠ z) :
    fiveTermResidual z w = -lobachevskyTriangle 0 1 z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at hz
  by_cases hre : z.re = 1 / 2
  · set ζ : ℕ → ℂ := fun n => z + Complex.ofReal (1 / (n + 1 : ℝ)) with hζdef
    have hζ : Filter.Tendsto ζ Filter.atTop (𝓝 z) := by
      have hr : Filter.Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)))
          Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Filter.Tendsto (fun n : ℕ => Complex.ofReal (1 / (n + 1 : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa only [Complex.ofReal_zero, Function.comp_def] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr
      have h2 : Filter.Tendsto
          (fun n : ℕ => z + Complex.ofReal (1 / (n + 1 : ℝ)))
          Filter.atTop (𝓝 (z + 0)) := tendsto_const_nhds.add h1
      simpa [hζdef] using h2
    have hev : ∀ᶠ n in Filter.atTop,
        fiveTermResidual (ζ n) w = -lobachevskyTriangle 0 1 (ζ n) := by
      have hnw : ∀ᶠ n in Filter.atTop, ζ n ≠ w := hζ.eventually_ne hwz.symm
      filter_upwards [hnw] with n hnw
      apply fiveTermResidual_eq_neg_of_re_ne
      · simp [hζdef, hz]
      · simp only [hζdef, Complex.add_re, Complex.ofReal_re]
        rw [hre]
        have hpos : (0:ℝ) < 1 / (n + 1 : ℝ) := by positivity
        intro hcon
        linarith
      · exact hw0
      · exact hw1
      · exact hnw.symm
    have hlimL : Filter.Tendsto (fun n => fiveTermResidual (ζ n) w)
        Filter.atTop (𝓝 (fiveTermResidual z w)) :=
      (continuousAt_fiveTermResidual_in_z hz0 hz1 hw0 hw1 hwz).tendsto.comp hζ
    have hlimR : Filter.Tendsto (fun n => -lobachevskyTriangle 0 1 (ζ n))
        Filter.atTop (𝓝 (-lobachevskyTriangle 0 1 z)) :=
      ((continuousAt_lobachevskyTriangle (a := (0:ℂ)) (b := (1:ℂ))
        (c0 := z) one_ne_zero hz0 hz1).neg.tendsto).comp hζ
    have hlimL2 : Filter.Tendsto (fun n => -lobachevskyTriangle 0 1 (ζ n))
        Filter.atTop (𝓝 (fiveTermResidual z w)) :=
      Filter.Tendsto.congr' hev hlimL
    exact tendsto_nhds_unique hlimL2 hlimR
  · exact fiveTermResidual_eq_neg_of_re_ne hz hre hw0 hw1 hwz

private theorem fiveTermResidual_eq_neg_of_tendsto_im_pos {z w : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hwz : w ≠ z) {ζ : ℕ → ℂ} (hζ : Filter.Tendsto ζ Filter.atTop (𝓝 z))
    (him : ∀ᶠ n in Filter.atTop, 0 < (ζ n).im)
    (hww : ∀ᶠ n in Filter.atTop, ζ n ≠ w) :
    fiveTermResidual z w = -lobachevskyTriangle 0 1 z := by
  have hev : ∀ᶠ n in Filter.atTop,
      fiveTermResidual (ζ n) w = -lobachevskyTriangle 0 1 (ζ n) := by
    filter_upwards [him, hww] with n him hnw
    exact fiveTermResidual_eq_neg_of_im_pos him hw0 hw1 hnw.symm
  have hlimL : Filter.Tendsto (fun n => fiveTermResidual (ζ n) w)
      Filter.atTop (𝓝 (fiveTermResidual z w)) :=
    (continuousAt_fiveTermResidual_in_z hz0 hz1 hw0 hw1 hwz).tendsto.comp hζ
  have hlimR : Filter.Tendsto (fun n => -lobachevskyTriangle 0 1 (ζ n))
      Filter.atTop (𝓝 (-lobachevskyTriangle 0 1 z)) :=
    ((continuousAt_lobachevskyTriangle (a := (0:ℂ)) (b := (1:ℂ))
      (c0 := z) one_ne_zero hz0 hz1).neg.tendsto).comp hζ
  have hlimL2 : Filter.Tendsto (fun n => -lobachevskyTriangle 0 1 (ζ n))
      Filter.atTop (𝓝 (fiveTermResidual z w)) :=
    Filter.Tendsto.congr' hev hlimL
  exact tendsto_nhds_unique hlimL2 hlimR

private theorem fiveTermResidual_eq_neg {z w : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwz : w ≠ z) :
    fiveTermResidual z w = -lobachevskyTriangle 0 1 z := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · -- `Im z < 0`: conjugate to the upper half-plane case.
    have him : 0 < (starRingEnd ℂ z).im := by simp [h]
    have hwc0 : starRingEnd ℂ w ≠ 0 := by
      intro hcon
      apply hw0
      have h2 := congrArg (starRingEnd ℂ) hcon
      simpa using h2
    have hwc1 : starRingEnd ℂ w ≠ 1 := by
      intro hcon
      apply hw1
      have h2 := congrArg (starRingEnd ℂ) hcon
      simpa using h2
    have hwcz : starRingEnd ℂ w ≠ starRingEnd ℂ z := by
      intro hcon
      apply hwz
      have h2 := congrArg (starRingEnd ℂ) hcon
      simpa using h2
    have hpos := fiveTermResidual_eq_neg_of_im_pos him hwc0 hwc1 hwcz
    have hconjF : fiveTermResidual (starRingEnd ℂ z) (starRingEnd ℂ w) =
        -fiveTermResidual z w := by
      have tI : lobachevskyTriangle 1 (starRingEnd ℂ z)⁻¹
          (starRingEnd ℂ w)⁻¹ = -lobachevskyTriangle 1 z⁻¹ w⁻¹ := by
        simpa using lobachevskyTriangle_conj (1 : ℂ) (z⁻¹) (w⁻¹)
      have tA : lobachevskyTriangle 1 (starRingEnd ℂ z) (starRingEnd ℂ w) =
          -lobachevskyTriangle 1 z w := by
        simpa using lobachevskyTriangle_conj (1 : ℂ) z w
      have tB : lobachevskyTriangle 0 (starRingEnd ℂ z) (starRingEnd ℂ w) =
          -lobachevskyTriangle 0 z w := by
        simpa using lobachevskyTriangle_conj (0 : ℂ) z w
      have tC : lobachevskyTriangle 0 1 (starRingEnd ℂ w) =
          -lobachevskyTriangle 0 1 w := by
        simpa using lobachevskyTriangle_conj (0 : ℂ) (1 : ℂ) w
      unfold fiveTermResidual
      rw [tI, tA, tB, tC]
      ring
    have ht : lobachevskyTriangle 0 1 (starRingEnd ℂ z) =
        -lobachevskyTriangle 0 1 z := by
      simpa using lobachevskyTriangle_conj (0 : ℂ) (1 : ℂ) z
    rw [hconjF, ht] at hpos
    linarith
  · -- `Im z = 0`: approximate from the upper half-plane.
    set ζ : ℕ → ℂ := fun n => z + Complex.ofReal (1 / (n + 1 : ℝ)) * Complex.I
      with hζdef
    have hζ : Filter.Tendsto ζ Filter.atTop (𝓝 z) := by
      have hr : Filter.Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)))
          Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Filter.Tendsto
          (fun n : ℕ => Complex.ofReal (1 / (n + 1 : ℝ)) * Complex.I)
          Filter.atTop (𝓝 0) := by
        have h2 := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr).mul
          (tendsto_const_nhds (x := Complex.I))
        simpa only [Complex.ofReal_zero, Function.comp_def, zero_mul] using h2
      have h3 : Filter.Tendsto
          (fun n : ℕ => z + Complex.ofReal (1 / (n + 1 : ℝ)) * Complex.I)
          Filter.atTop (𝓝 (z + 0)) := tendsto_const_nhds.add h1
      simpa [hζdef] using h3
    apply fiveTermResidual_eq_neg_of_tendsto_im_pos hz0 hz1 hw0 hw1 hwz hζ
    · filter_upwards with n
      simp only [hζdef, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [h]
      have hpos : (0:ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · exact hζ.eventually_ne hwz.symm
  · exact fiveTermResidual_eq_neg_of_im_pos h hw0 hw1 hwz

end Complex

open Complex in
/-- **Five-term relation for the signed Lobachevsky triangle function.** For `z ≠ 0` and `w ≠ 0`,
the signed Lobachevsky triangle function `L = Complex.lobachevskyTriangle` satisfies
`L(1, z⁻¹, w⁻¹) - L(1, z, w) + L(0, z, w) - L(0, 1, w) + L(0, 1, z) = 0`. For `z ∉ {0, 1}` and
`w ∉ {0, 1, z}` this is the relation for the five distinct points `∞, 0, 1, z, w`; when `z = 1`,
`w = 1` or `w = z`, three terms have a repeated vertex and vanish, and the other two cancel. -/
theorem MathlibExt.Complex.lobachevskyTriangle_five_term {z w : ℂ} (hz0 : z ≠ 0) (hw0 : w ≠ 0) :
    lobachevskyTriangle 1 z⁻¹ w⁻¹ - lobachevskyTriangle 1 z w + lobachevskyTriangle 0 z w -
      lobachevskyTriangle 0 1 w + lobachevskyTriangle 0 1 z = 0 := by
  have hrep : ∀ a b : ℂ, lobachevskyTriangle a a b = 0 ∧ lobachevskyTriangle a b b = 0 ∧
      lobachevskyTriangle a b a = 0 := fun a b =>
    ⟨lobachevskyTriangle_eq_zero_of_signedArea2_eq_zero (by simp [signedArea2]),
      lobachevskyTriangle_eq_zero_of_signedArea2_eq_zero (by unfold signedArea2; ring),
      lobachevskyTriangle_eq_zero_of_signedArea2_eq_zero (by simp [signedArea2])⟩
  by_cases hz1 : z = 1
  · subst hz1
    simp only [inv_one, (hrep 1 _).1, (hrep 0 1).2.1]
    ring
  by_cases hw1 : w = 1
  · subst hw1
    simp only [inv_one, (hrep 1 _).2.2, (hrep 0 1).2.1, lobachevskyTriangle_swap 0 1 z]
    ring
  by_cases hwz : w = z
  · subst hwz
    simp only [(hrep 1 _).2.1, (hrep 0 _).2.1]
    ring
  have h := fiveTermResidual_eq_neg hz0 hz1 hw0 hw1 hwz
  unfold fiveTermResidual at h
  linarith

end
