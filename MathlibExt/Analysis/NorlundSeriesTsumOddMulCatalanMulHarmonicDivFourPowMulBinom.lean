/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.OddWeightedCatalanSeries

/-!
# The odd-weighted Catalan series with harmonic numbers

For complex `z` with `1 / 2 < z.re`, differentiate the odd-weighted Catalan series
using a summable bound on an open half-plane. The digamma derivative series then
expresses its harmonic-weighted sum.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
  Nörlund*, INTEGERS 25 (2025), Article A18; arXiv:2410.22343, Theorem 7, identity (33).
-/

open Filter Finset Topology

namespace MetaMathlibExt

@[expose] public section

private noncomputable def weight (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (n : ℂ) + 1) * catalan n /
    (4 ^ n * ∏ j ∈ Icc 1 n, (z + j) / j)

private lemma weight_eq_product (n : ℕ) (z : ℂ) :
    weight n z = ((2 * (n : ℂ) + 1) * catalan n / 4 ^ n) *
      ∏ j ∈ Icc 1 n, (j : ℂ) / (z + j) := by
  rw [weight, div_mul_eq_div_div, div_eq_mul_inv, ← prod_inv_distrib]
  simp only [inv_div]

private lemma weight_norm_le (n : ℕ) {x : ℝ} (hx : 0 < x) {w : ℂ}
    (hw : x ≤ w.re) : ‖weight n w‖ ≤ ‖weight n (x : ℂ)‖ := by
  rw [weight_eq_product, weight_eq_product, norm_mul, norm_mul, norm_prod, norm_prod]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_) (norm_nonneg _)
  intro j _
  have hle : x + (j : ℝ) ≤ ‖w + j‖ := by
    have h := Complex.re_le_norm (w + j)
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have heq : ‖(x : ℂ) + (j : ℂ)‖ = x + (j : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_div, norm_div, norm_natCast, heq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity) hle

private lemma reciprocal_binom_derivative (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Icc 1 n, (j : ℂ) / (w + j))
      (-(∏ j ∈ Icc 1 n, (j : ℂ) / (z + j)) *
        (Complex.digamma (n + z + 1) - Complex.digamma (z + 1))) z := by
  induction n with
  | zero => simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have hne : z + (n + 1 : ℕ) ≠ 0 := by
      intro h
      have h := congrArg Complex.re h
      simp at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp (m : ℕ) : (n : ℂ) + z + 1 ≠ -(m : ℂ) := by
      intro h
      have h := congrArg Complex.re h
      simp at h
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have hd := (hasDerivAt_const z ((n + 1 : ℕ) : ℂ)).div
      ((hasDerivAt_id z).add_const ((n + 1 : ℕ) : ℂ)) hne
    have h := ih.mul hd
    simp_rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    convert h using 1
    · rfl
    · simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one]
      rw [Nat.cast_succ, show (n : ℂ) + 1 + z + 1 = ((n : ℂ) + z + 1) + 1 by ring,
        Complex.digamma_apply_add_one _ hp]
      push_cast at hne ⊢
      rw [show (n : ℂ) + z + 1 = z + (n + 1) by ring]
      field_simp [hne]
      ring

private lemma weight_derivative (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (weight n)
      (-weight n z * (Complex.digamma (n + z + 1) - Complex.digamma (z + 1))) z := by
  have h := (reciprocal_binom_derivative n hz).const_mul
    ((2 * (n : ℂ) + 1) * catalan n / 4 ^ n)
  convert h using 1
  · funext w
    exact weight_eq_product n w
  · rw [weight_eq_product]
    ring

private lemma weight_derivatives_hasSum {z : ℂ} (hz : 1 / 2 < z.re) :
    HasSum (fun n : ℕ ↦ -weight n z *
      (Complex.digamma (n + z + 1) - Complex.digamma (z + 1)))
      (deriv (fun w : ℂ ↦ ∑' n : ℕ, weight n w) z) := by
  let x : ℝ := (z.re + 1 / 2) / 2
  have hx : 1 / 2 < x := by dsimp [x]; linarith
  have hxz : x < z.re := by dsimp [x]; linarith
  have hs : Summable (fun n : ℕ ↦ ‖weight n (x : ℂ)‖) :=
    (summable_odd_mul_catalan_div_four_pow_mul_binom (z := (x : ℂ)) hx).norm
  have hopen : IsOpen {w : ℂ | x < w.re} := isOpen_Ioi.preimage Complex.continuous_re
  have h := Complex.hasSum_deriv_of_summable_norm hs
    (F := weight) (U := {w : ℂ | x < w.re})
    (fun n w hw ↦ (weight_derivative n (by
      change x < w.re at hw
      linarith)).differentiableAt.differentiableWithinAt)
    hopen (fun n w hw ↦ weight_norm_le n (by linarith) (le_of_lt hw)) hxz
  exact h.congr_fun fun n ↦ (weight_derivative n (by linarith)).deriv.symm

private lemma digamma_derivative {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2) z := by
  have hp (m : ℕ) : z ≠ -(m : ℂ) := by
    intro h
    have h := congrArg Complex.re h
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := (Complex.analyticAt_digamma z hp).differentiableAt.hasDerivAt
  have heq : deriv Complex.digamma z = ∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2 := by
    simpa [iteratedDeriv_one] using Complex.iteratedDeriv_digamma (n := 1) (by omega) hz
  rwa [heq] at h

private lemma closed_form_derivative {z : ℂ} (hz : 1 / 2 < z.re) :
    HasDerivAt (fun w : ℂ ↦ 2 * w * (Complex.digamma w - Complex.digamma (w - 1 / 2)))
      (2 * (Complex.digamma z - Complex.digamma (z - 1 / 2)) -
        2 * z * ∑' j : ℕ, (1 / ((j : ℂ) + z - 1 / 2) ^ 2 - 1 / ((j : ℂ) + z) ^ 2)) z := by
  have hzh : 0 < (z - 1 / 2).re := by simp; linarith
  have hs (w : ℂ) : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + w) ^ 2) := by
    have h := (Complex.summable_norm_one_div_add_nat_succ_sq (w - 1)).of_norm
    convert h using 1
    funext j
    congr 2
    push_cast
    ring
  have h := ((hasDerivAt_id z).const_mul 2).mul
    ((digamma_derivative (by linarith : 0 < z.re)).sub
      ((digamma_derivative hzh).comp z ((hasDerivAt_id z).sub_const (1 / 2))))
  convert h using 1
  · rfl
  · simp only [Pi.sub_apply, Function.comp_apply, id_eq, mul_one]
    have hs' : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + z - 1 / 2) ^ 2) :=
      (hs (z - 1 / 2)).congr (fun j ↦ by congr 2; ring)
    rw [hs'.tsum_sub (hs z)]
    simp_rw [add_sub_assoc]
    ring

/-- **Adegoke–Frontczak series with odd weights, Catalan numbers and harmonic numbers.** Let $z$
be a complex number with $\operatorname{Re} z > \frac12$. Write $C_n$ for the $n$-th Catalan
number, $\psi$ for the digamma function, $\gamma$ for the Euler–Mascheroni constant,
$H_\alpha = \psi(\alpha + 1) + \gamma$ for complex $\alpha$, and
$\binom{n+z}{n} = \prod_{j=1}^{n} \frac{z+j}{j}$. Then
$$
\sum_{n \ge 0} \frac{(2n+1)\, C_n\, H_{n+z}}{4^n \binom{n+z}{n}} =
2\,(z H_z - 1)\bigl(\psi(z) - \psi(z - \tfrac12)\bigr) +
2z \sum_{j \ge 0} \Bigl(\frac{1}{(j + z - \frac12)^2} - \frac{1}{(j + z)^2}\Bigr).
$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18; arXiv:2410.22343, Theorem 7, identity (33)
(`integers-2025-A18-thm-6`). -/
public theorem tsum_odd_mul_catalan_mul_harmonic_div_four_pow_mul_binom {z : ℂ}
    (hz : 1 / 2 < z.re) :
    ∑' n : ℕ, (2 * (n : ℂ) + 1) * catalan n *
        (Complex.digamma (n + z + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j) =
      2 * (z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant) - 1) *
          (Complex.digamma z - Complex.digamma (z - 1 / 2)) +
        2 * z * ∑' j : ℕ, (1 / ((j : ℂ) + z - 1 / 2) ^ 2 - 1 / ((j : ℂ) + z) ^ 2) := by
  have heq : (fun w : ℂ ↦ ∑' n : ℕ, weight n w) =ᶠ[𝓝 z]
      (fun w ↦ 2 * w * (Complex.digamma w - Complex.digamma (w - 1 / 2))) := by
    filter_upwards [(isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hz] with w hw
    exact tsum_odd_mul_catalan_div_four_pow_mul_binom hw
  have hd := weight_derivatives_hasSum hz
  rw [heq.deriv_eq, (closed_form_derivative hz).deriv] at hd
  have hs : HasSum (fun n : ℕ ↦ weight n z)
      (2 * z * (Complex.digamma z - Complex.digamma (z - 1 / 2))) := by
    have h := (summable_odd_mul_catalan_div_four_pow_mul_binom hz).hasSum
    rwa [tsum_odd_mul_catalan_div_four_pow_mul_binom hz] at h
  have hh := (hs.mul_right (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)).sub hd
  convert hh.tsum_eq using 1
  · apply tsum_congr
    intro n
    unfold weight
    ring
  · ring

end

end MetaMathlibExt
