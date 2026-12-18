/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.CatalanDigammaSeries
import MathlibExt.Analysis.HalfIntegerHarmonic
import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts

/-!
# An odd harmonic Catalan series over central binomial coefficients

## Main results

`MetaMathlibExt.tsum_catalan_mul_odd_harmonic_div_choose_mul_centralBinom`
evaluates the series for every positive natural parameter by differentiating
the Catalan digamma identity and using half-integer harmonic values.

## Proof

`MetaMathlibExt.catalanCoefficient` and `MetaMathlibExt.catalanCoefficient_eq`
give the reciprocal-product representation.
`MetaMathlibExt.catalanCoefficient_hasDerivAt`,
`MetaMathlibExt.catalanCoefficient_norm_le`,
`MetaMathlibExt.catalanCoefficient_summable_quarter`, and
`MetaMathlibExt.catalanCoefficient_derivative_sum` justify differentiation.
`MetaMathlibExt.Gamma_half_nat` and `MetaMathlibExt.catalanCoefficient_half`
identify the half-integer coefficients.
`MetaMathlibExt.digamma_derivative_half_difference` and
`MetaMathlibExt.catalanCoefficient_half_weight` evaluate the derivative and weight.

## References

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343).
-/

open Filter Finset Topology

namespace MetaMathlibExt

private noncomputable def catalanCoefficient (n : ℕ) (z : ℂ) : ℂ :=
  (catalan n : ℂ) / 4 ^ n * ∏ j ∈ range n, ((j : ℂ) + 1) / (z + j + 1)

private lemma catalanCoefficient_eq (n : ℕ) (z : ℂ) :
    catalanCoefficient n z = (catalan n : ℂ) /
      (4 ^ n * ∏ j ∈ Icc 1 n, (z + j) / j) := by
  have hp : (∏ j ∈ range n, ((j : ℂ) + 1) / (z + j + 1)) =
      ∏ j ∈ Icc 1 n, (j : ℂ) / (z + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      push_cast
      congr 2
      ring
  rw [catalanCoefficient, hp]
  simp only [div_eq_mul_inv, prod_mul_distrib, prod_inv_distrib, mul_inv_rev, inv_inv]
  ring

private lemma catalanCoefficient_hasDerivAt (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (catalanCoefficient n)
      (-catalanCoefficient n z * ∑ j ∈ range n, 1 / (z + j + 1)) z := by
  have hp : HasDerivAt
      (fun w : ℂ ↦ ∏ j ∈ range n, ((j : ℂ) + 1) / (w + j + 1))
      (-(∏ j ∈ range n, ((j : ℂ) + 1) / (z + j + 1)) *
        ∑ j ∈ range n, 1 / (z + j + 1)) z := by
    induction n with
    | zero => simpa using hasDerivAt_const z (1 : ℂ)
    | succ n ih =>
      have hne : z + n + 1 ≠ 0 := by
        apply ne_of_apply_ne Complex.re
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re]
        positivity
      have hd := ((hasDerivAt_id z).add_const (n : ℂ)).add_const 1
      have h := ih.mul ((hasDerivAt_const z ((n : ℂ) + 1)).div hd hne)
      simp only [prod_range_succ, sum_range_succ] at h ⊢
      convert h using 1
      · funext w
        rfl
      · simp only [Pi.div_apply, id_eq, div_eq_mul_inv, ← inv_pow]
        ring
  convert hp.const_mul ((catalan n : ℂ) / 4 ^ n) using 1
  · rfl
  · simp only [catalanCoefficient]
    ring

private lemma catalanCoefficient_norm_le (n : ℕ) {z : ℂ} (hz : 1 / 4 < z.re) :
    ‖catalanCoefficient n z‖ ≤ ‖catalanCoefficient n (1 / 4)‖ := by
  simp only [catalanCoefficient, norm_mul, norm_prod, norm_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro j _
  have hd : ‖(1 / 4 : ℂ) + j + 1‖ ≤ ‖z + j + 1‖ := by
    rw [show (1 / 4 : ℂ) + j + 1 = ((1 / 4 + (j : ℝ) + 1 : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h := Complex.re_le_norm (z + j + 1)
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
    linarith
  apply div_le_div_of_nonneg_left (norm_nonneg _) _ hd
  rw [show (1 / 4 : ℂ) + j + 1 = ((1 / 4 + (j : ℝ) + 1 : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  positivity

private lemma catalanCoefficient_summable_quarter :
    Summable (fun n ↦ ‖catalanCoefficient n (1 / 4)‖) := by
  have hcot : Complex.cot ((Real.pi : ℂ) * (1 / 4)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), Complex.ofReal_one]
  have hψ := Complex.digamma_one_sub (s := 1 / 4) (by
    intro m hm
    have h := congrArg Complex.re hm
    norm_num at h
    have h0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    have h1 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    omega)
  rw [hcot, mul_one] at hψ
  have ht := tsum_catalan_div_four_pow_mul_binom (z := 1 / 4) (by norm_num)
  have hv : (∑' n : ℕ, catalanCoefficient n (1 / 4)) = (Real.pi : ℂ) / 2 := by
    simp_rw [catalanCoefficient_eq]
    rw [ht]
    norm_num at hψ ⊢
    linear_combination hψ / 2
  have hs : Summable (fun n ↦ catalanCoefficient n (1 / 4)) := by
    by_contra h
    have hzero := tsum_eq_zero_of_not_summable h
    rw [hv] at hzero
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)) hzero
  exact hs.norm

private lemma catalanCoefficient_derivative_sum {z : ℂ} (hz : 1 / 4 < z.re) :
    HasSum (fun n : ℕ ↦ -catalanCoefficient n z *
      ∑ j ∈ range n, 1 / (z + j + 1))
      (-2 * (Complex.digamma z - Complex.digamma (z + 1 / 2)) -
        2 * z * (deriv Complex.digamma z - deriv Complex.digamma (z + 1 / 2))) := by
  let U : Set ℂ := {w | 1 / 4 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf (n : ℕ) : DifferentiableOn ℂ (catalanCoefficient n) U := by
    intro w hw
    exact (catalanCoefficient_hasDerivAt n (by
      change 1 / 4 < w.re at hw
      linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.hasSum_deriv_of_summable_norm catalanCoefficient_summable_quarter
    hf hopen (fun n w hw ↦ catalanCoefficient_norm_le n hw) hz
  have hp (w : ℂ) (hw : 0 < w.re) (k : ℕ) : w ≠ -(k : ℂ) := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₁ := (Complex.analyticAt_digamma z (hp z (by linarith))).differentiableAt.hasDerivAt
  have h₂ := (Complex.analyticAt_digamma (z + 1 / 2)
    (hp _ (by norm_num; linarith))).differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id z).add_const (1 / 2))
  have hd := (((hasDerivAt_id z).const_mul (-2)).mul (h₁.sub h₂))
  have he : (fun w : ℂ ↦ ∑' n, catalanCoefficient n w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2))) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp_rw [catalanCoefficient_eq]
    exact tsum_catalan_div_four_pow_mul_binom (by change 1 / 4 < w.re at hw; linarith)
  have hd' : HasDerivAt
      (fun w : ℂ ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2)))
      (-2 * (Complex.digamma z - Complex.digamma (z + 1 / 2)) -
        2 * z * (deriv Complex.digamma z - deriv Complex.digamma (z + 1 / 2))) z := by
    change HasDerivAt
      (fun w : ℂ ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2)))
      (-2 * 1 * (Complex.digamma z - Complex.digamma (z + 1 / 2)) +
        -2 * z * (deriv Complex.digamma z - deriv Complex.digamma (z + 1 / 2) * 1)) z at hd
    simpa only [mul_one, neg_mul, sub_eq_add_neg] using hd
  rw [he.deriv_eq, hd'.deriv] at h
  simpa only [(catalanCoefficient_hasDerivAt _ (by linarith : 0 < z.re)).deriv,
    mul_one, neg_mul, sub_eq_add_neg] using h

private lemma Gamma_half_nat (r : ℕ) :
    Complex.Gamma ((r : ℂ) + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) * (r.centralBinom : ℂ) * (r.factorial : ℂ) / 4 ^ r := by
  have hp (m : ℕ) : (r : ℂ) ≠ -((m : ℂ) + 1) := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
  have h := Gamma_add_half_and_Gamma_half_sub_nat.1 (r : ℂ) hp
  rw [show 2 * (r : ℂ) + 1 = ((2 * r : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (2 : ℂ) ^ (2 * (r : ℂ)) = (4 : ℂ) ^ r by
      rw [show 2 * (r : ℂ) = ((2 * r : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast, pow_mul]
      norm_num] at h
  have hf : (r.centralBinom : ℂ) * (r.factorial : ℂ) * (r.factorial : ℂ) =
      ((2 * r).factorial : ℂ) := by
    exact_mod_cast (by simpa [Nat.centralBinom, two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial r r)
  rw [h, ← hf]
  have hn : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  field_simp

private lemma catalanCoefficient_half (m n : ℕ) :
    catalanCoefficient n ((m : ℂ) - 1 / 2) =
      (m.centralBinom : ℂ) * (catalan n : ℂ) /
        (((n + m).choose m : ℂ) * ((n + m).centralBinom : ℂ)) := by
  have hp (w : ℂ) : Finset.prod (range n) (fun j : ℕ ↦ w + j) =
      (ascPochhammer ℂ n).eval w := by
    induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]
  have hprod : (∏ j ∈ range n, ((j : ℂ) + 1) / ((m : ℂ) - 1 / 2 + j + 1)) =
      (n.factorial : ℂ) / (ascPochhammer ℂ n).eval ((m : ℂ) + 1 / 2) := by
    rw [prod_div_distrib]
    have he : (fun j : ℕ ↦ (m : ℂ) - 1 / 2 + j + 1) =
        (fun j : ℕ ↦ (m : ℂ) + 1 / 2 + j) := by funext j; ring
    rw [he, hp]
    have hn : (∏ j ∈ range n, ((j : ℂ) + 1)) = (n.factorial : ℂ) := by
      have he : (fun j : ℕ ↦ (j : ℂ) + 1) = (fun j : ℕ ↦ (1 : ℂ) + j) := by
        funext j
        ring
      rw [he, hp, ascPochhammer_eval_one]
    rw [hn]
  have hne (j : ℕ) : (m : ℂ) + 1 / 2 ≠ -(j : ℂ) := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  have hg := Complex.Gamma_add_nat_div_Gamma_eq (n := n) ((m : ℂ) + 1 / 2) hne
  rw [show (m : ℂ) + 1 / 2 + n = ((n + m : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    Gamma_half_nat, Gamma_half_nat] at hg
  have hc : ((n + m).choose m : ℂ) =
      ((n + m).factorial : ℂ) / ((n.factorial : ℂ) * (m.factorial : ℂ)) := by
    simpa only [Nat.add_comm, mul_comm] using (Nat.cast_add_choose ℂ (a := m) (b := n))
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hb (k : ℕ) : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [catalanCoefficient, hprod, ← hg, hc, pow_add]
  field_simp [hf, hb, hπ]

private lemma digamma_derivative_half_difference (k : ℕ) :
    deriv Complex.digamma ((k : ℂ) + 1 / 2) -
        deriv Complex.digamma ((k : ℂ) + 1) =
      2 * riemannZeta 2 - 4 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) ^ 2 +
        ∑ j ∈ range k, 1 / ((j : ℂ) + 1) ^ 2 := by
  have hd (z : ℂ) (hz : 0 < z.re) : deriv Complex.digamma z =
      ∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2 := by
    simpa using Complex.iteratedDeriv_digamma (n := 1) (by norm_num) hz
  have hs (z : ℂ) : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + z) ^ 2) := by
    have h := (Complex.summable_norm_one_div_add_nat_succ_sq (z - 1)).of_norm
    convert h using 1
    funext j
    push_cast
    congr 2
    ring
  have hb : (∑' j : ℕ, 1 / ((j : ℂ) + 1) ^ 2) = riemannZeta 2 := by
    rw [← hd 1 (by norm_num)]
    have h := Complex.iteratedDeriv_digamma_one (n := 1) (by norm_num)
    norm_num at h
    exact h
  have hi : (∑' j : ℕ, 1 / ((j : ℂ) + ((k : ℂ) + 1)) ^ 2) =
      riemannZeta 2 - ∑ j ∈ range k, 1 / ((j : ℂ) + 1) ^ 2 := by
    have h := (hs 1).sum_add_tsum_nat_add k
    rw [hb] at h
    have he : (fun j : ℕ ↦ 1 / ((j : ℂ) + ((k : ℂ) + 1)) ^ 2) =
        (fun j : ℕ ↦ 1 / (((j + k : ℕ) : ℂ) + 1) ^ 2) := by
      funext j
      push_cast
      ring
    rw [he]
    linear_combination h
  have hh := (harmonic_nat_sub_half_values k).2.1
  simp only [add_assoc] at hh
  rw [(hs 1).tsum_sub (hs _), hb] at hh
  rw [hd _ (by norm_num; positivity), hd _ (by norm_num; positivity), hi]
  linear_combination -hh

private lemma catalanCoefficient_half_weight (m n : ℕ) :
    (∑ j ∈ range n, 1 / ((m : ℂ) - 1 / 2 + j + 1)) =
      2 * ((∑ j ∈ range (n + m), 1 / (2 * (j : ℂ) + 1)) -
        ∑ j ∈ range m, 1 / (2 * (j : ℂ) + 1)) := by
  rw [Nat.add_comm n m, sum_range_add]
  simp only [add_sub_cancel_left]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  rw [show (m : ℂ) - 1 / 2 + j + 1 = (2 * (m + j) + 1) / 2 by ring]
  simp only [one_div, inv_div]
  ring

@[expose] public section

/-- **An odd harmonic Catalan series over central binomial coefficients.** Let $m$ be a positive
integer and $C_n$ the $n$th Catalan number, and write $H_n = \sum_{j=1}^{n} \frac{1}{j}$,
$H^{(2)}_n = \sum_{j=1}^{n} \frac{1}{j^2}$, $O_n = \sum_{j=1}^{n} \frac{1}{2j - 1}$ and
$O^{(2)}_n = \sum_{j=1}^{n} \frac{1}{(2j - 1)^2}$. Then
$$\sum_{n=0}^{\infty} \frac{C_n O_{n+m}}{\binom{n+m}{m} \binom{2(n+m)}{n+m}} =
\frac{m}{4 \binom{2(m-1)}{m-1}} \Bigl(H^{(2)}_{m-1} + \frac{\pi^2}{3} - 4 O^{(2)}_{m-1} +
2 O_{m-1} \bigl(H_{m-1} - 2 O_{m-1} + 2 \log 2\bigr)\Bigr).$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 13, identity (30)
(`integers-2025-A18-thm-13`). -/
public theorem tsum_catalan_mul_odd_harmonic_div_choose_mul_centralBinom {m : ℕ}
    (hm : 0 < m) :
    ∑' n : ℕ, (catalan n : ℝ) * (∑ j ∈ Finset.range (n + m), 1 / (2 * (j : ℝ) + 1)) /
        (((n + m).choose m : ℝ) * ((n + m).centralBinom : ℝ)) =
      (m : ℝ) / 4 / ((m - 1).centralBinom : ℝ) *
        (∑ j ∈ Finset.range (m - 1), 1 / ((j : ℝ) + 1) ^ 2 + 2 * (Real.pi ^ 2 / 6) -
          4 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℝ) + 1) ^ 2 +
          2 * (∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℝ) + 1)) *
            ((harmonic (m - 1) : ℝ) - 2 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℝ) + 1) +
              2 * Real.log 2))
    := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one]
  let z : ℂ := (k : ℂ) + 1 / 2
  let A : ℂ := (harmonic k : ℂ) - 2 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) +
    2 * (Real.log 2 : ℂ)
  let D : ℂ := (∑ j ∈ range k, 1 / ((j : ℂ) + 1) ^ 2) + 2 * riemannZeta 2 -
    4 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) ^ 2
  let O : ℂ := ∑ j ∈ range (k + 1), 1 / (2 * (j : ℂ) + 1)
  have hz : 1 / 4 < z.re := by
    dsimp [z]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hψ : Complex.digamma z - Complex.digamma (z + 1 / 2) = -A := by
    have hh := (harmonic_nat_sub_half_values k).1
    rw [show z + 1 / 2 = (k : ℂ) + 1 by dsimp [z]; ring,
      Complex.digamma_nat_add_one]
    dsimp [A, z]
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    linear_combination hh
  have hD : deriv Complex.digamma z - deriv Complex.digamma (z + 1 / 2) = D := by
    rw [show z + 1 / 2 = (k : ℂ) + 1 by dsimp [z]; ring]
    dsimp [z, D]
    linear_combination digamma_derivative_half_difference k
  have hs : Summable (fun n ↦ catalanCoefficient n z) :=
    catalanCoefficient_summable_quarter.of_norm_bounded (fun n ↦ catalanCoefficient_norm_le n hz)
  have hsum : HasSum (fun n ↦ catalanCoefficient n z) (2 * z * A) := by
    have ht := tsum_catalan_div_four_pow_mul_binom (z := z) (by linarith)
    simp_rw [← catalanCoefficient_eq] at ht
    rw [hψ] at ht
    convert hs.hasSum using 1
    rw [ht]
    ring
  have hd := catalanCoefficient_derivative_sum hz
  rw [hψ, hD] at hd
  have h := ((hsum.mul_left O).sub (hd.mul_left (1 / 2))).div_const ((k + 1).centralBinom : ℂ)
  have hb (n : ℕ) : (n.centralBinom : ℂ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero n
  have hterm (n : ℕ) :
      (O * catalanCoefficient n z - (1 / 2) *
          (-catalanCoefficient n z * ∑ j ∈ range n, 1 / (z + j + 1))) /
          ((k + 1).centralBinom : ℂ) =
        (catalan n : ℂ) * (∑ j ∈ range (n + (k + 1)), 1 / (2 * (j : ℂ) + 1)) /
          (((n + (k + 1)).choose (k + 1) : ℂ) * ((n + (k + 1)).centralBinom : ℂ)) := by
    have he : z = ((k + 1 : ℕ) : ℂ) - 1 / 2 := by push_cast [z]; ring
    rw [he, catalanCoefficient_half_weight, catalanCoefficient_half]
    dsimp [O]
    field_simp [hb]
    ring
  have hw := h.congr_fun (fun n ↦ (hterm n).symm)
  have hrec : ((k : ℂ) + 1) * ((k + 1).centralBinom : ℂ) =
      2 * (2 * (k : ℂ) + 1) * (k.centralBinom : ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hodd : (2 * (k : ℂ) + 1) ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    norm_num
    positivity
  have hr : z / ((k + 1).centralBinom : ℂ) =
      ((k : ℂ) + 1) / 4 / (k.centralBinom : ℂ) := by
    dsimp only [z]
    field_simp [hb]
    linear_combination -2 * hrec
  have hv : (O * (2 * z * A) - 1 / 2 *
        (-2 * -A - 2 * z * D)) / ((k + 1).centralBinom : ℂ) =
      ((k : ℂ) + 1) / 4 / (k.centralBinom : ℂ) *
        (D + 2 * (∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1)) * A) := by
    calc
      _ = z / ((k + 1).centralBinom : ℂ) *
          (D + 2 * (∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1)) * A) := by
        dsimp only [O, z]
        rw [sum_range_succ]
        field_simp [hb, hodd]
        ring
      _ = _ := by rw [hr]
  rw [hv] at hw
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  rw [hw.tsum_eq]
  dsimp only [A, D]
  rw [riemannZeta_two]

end

end MetaMathlibExt
