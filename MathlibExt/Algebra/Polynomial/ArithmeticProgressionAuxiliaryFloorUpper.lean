/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Analysis.SpecialFunctions.RpowRationalLowerBound

/-!
# Strict upper bounds for powers of the arithmetic-progression auxiliary root

For natural numbers `m ≥ 2`, `a`, `d > 0` with `(m + 1) * d < 2 * a`, let `lam > 0`
solve Kakuma's auxiliary equation (3). The bound `a * lam ^ p < a + p * d` for
`1 ≤ p ≤ m - 1` follows from a cubic comparison at `p = m - 1` and weighted AM–GM.

## References

* Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive Arithmetic
  Progression*, INTEGERS 26 (2026), Article A92, pp. 7–8, Proposition 4; p. 5, Lemmas 2 and 3.
  https://math.colgate.edu/~integers/aa92/aa92.pdf
* The factorization of the cubic at the rational comparison point follows `upper_at_last` in
  `MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryFloor`, proposed in
  https://github.com/facebookresearch/atlas-lean/pull/8083.
-/

namespace MetaMathlibExt

-- Compare the normalized cubic to its value at the rational lower bound for the root.
private theorem auxiliaryCubic_pos {u t x : ℝ} (hu : 0 < u) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hcut : u + 2 * t < 2) (hx : (2 + (u + 2 * t)) / (2 + u) < x) :
    0 < (1 + u) * (x ^ 3 + (1 - t) * x ^ 2) - (1 + (u + 2 * t)) * x - (1 + (u + t)) := by
  let v := u + 2 * t
  let y := (2 + v) / (2 + u)
  let N (z : ℝ) := (1 + u) * (z ^ 3 + (1 - t) * z ^ 2) - (1 + v) * z - (1 + (u + t))
  change 0 < N x
  have hv : 0 < v := by dsimp only [v]; positivity
  have hv₂ : v < 2 := hcut
  have hden : 0 < 2 + u := by positivity
  have hy : 1 ≤ y := by
    apply (le_div_iff₀ hden).2
    dsimp only [v]
    linarith
  have hyx : y < x := hx
  have hx₁ : 1 ≤ x := hy.trans hyx.le
  have hNy : 0 < N y := by
    have hid : N y * (2 + u) ^ 3 = u * t * ((2 + u) * (4 - v ^ 2) + 4 * t ^ 2) := by
      dsimp only [N, y, v]
      field_simp [hden.ne']
      ring
    have hgap : 0 < 4 - v ^ 2 := by
      calc
        0 < (2 - v) * (2 + v) := mul_pos (sub_pos.mpr hv₂) (by positivity)
        _ = _ := by ring
    have hpos : 0 < N y * (2 + u) ^ 3 := by rw [hid]; positivity
    exact pos_of_mul_pos_left hpos (by positivity)
  have hsum : 3 ≤ x ^ 2 + x * y + y ^ 2 + (1 - t) * (x + y) := by
    have hxx : (1 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
    have hxy : (1 : ℝ) * 1 ≤ x * y := by gcongr
    have hyy : (1 : ℝ) ^ 2 ≤ y ^ 2 := by gcongr
    have htxy := mul_nonneg (sub_nonneg.mpr ht₁) (show 0 ≤ x + y by linarith)
    linarith only [hxx, hxy, hyy, htxy]
  have hinc : 0 < (1 + u) * (x ^ 2 + x * y + y ^ 2 + (1 - t) * (x + y)) - (1 + v) := by
    have hweighted := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 + u by positivity)
    linarith only [hweighted, hu, hv₂]
  have hdiff : N x - N y = (x - y) *
      ((1 + u) * (x ^ 2 + x * y + y ^ 2 + (1 - t) * (x + y)) - (1 + v)) := by
    dsimp only [N]
    ring
  apply hNy.trans
  rw [← sub_pos, hdiff]
  exact mul_pos (sub_pos.mpr hyx) hinc

/-- **Strict upper bound on floors at powers of the auxiliary root.** Let $m \ge 2$, let $a$, $d$
be natural numbers with $d > 0$ and $(m + 1)d < 2a$, and let $\lambda > 0$ be a real number with
$a \lambda^{m+2} + (a - d) \lambda^{m+1} - (a + (m + 1)d) \lambda - (a + md) = 0$. Then
$\lfloor a \lambda^p \rfloor < a + pd$ for every integer $p$ with $1 \le p \le m - 1$.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 4
(`integers-2026-A92-prop-4`). -/
public theorem arithProgPoly_floor_lam_pow_lt {m a d : ℕ} (hm : 2 ≤ m) (hd : 0 < d)
    (had : (m + 1) * d < 2 * a) (lam : ℝ) (hlam : 0 < lam)
    (hG : (a : ℝ) * lam ^ (m + 2) + ((a : ℝ) - d) * lam ^ (m + 1) -
      ((a : ℝ) + (m + 1) * d) * lam - ((a : ℝ) + m * d) = 0) (p : ℕ) (hp1 : 1 ≤ p)
    (hpm : p ≤ m - 1) :
    ⌊(a : ℝ) * lam ^ p⌋ < (a : ℤ) + p * d := by
  have hda : d ≤ a := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ m + 1 by omega)
    omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast hd.trans_le hda
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let t : ℝ := d / a
  have ht : 0 < t := div_pos hd' ha'
  have ht₁ : t ≤ 1 := (div_le_one ha').2 (by exact_mod_cast hda)
  have hat : (a : ℝ) * t = d := by dsimp only [t]; field_simp
  have hcut : ((m : ℝ) + 1) * t < 2 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_lt_iff₀ ha']
    exact_mod_cast had
  have hpowLower : 1 + (m : ℝ) * t < lam ^ m := by
    apply lt_of_mul_lt_mul_left ?_ ha'.le
    nlinarith only [arithProgPoly_lam_pow_gt hm hd hda lam hlam hG, congrArg ((m : ℝ) * ·) hat]
  have hrat : (2 + ((m : ℝ) + 1) * t) / (2 + ((m : ℝ) - 1) * t) < lam := by
    refine (one_add_mul_rpow_inv_gt hm ht).trans ?_
    simpa only [one_div, Real.pow_rpow_inv_natCast hlam.le (by omega : m ≠ 0)] using
      Real.rpow_lt_rpow (show 0 ≤ 1 + (m : ℝ) * t by positivity) hpowLower (one_div_pos.mpr hm')
  let n := m - 1
  have hn : 0 < n := by dsimp only [n]; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : (n : ℝ) = (m : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega))
  let u := (n : ℝ) * t
  have hu : 0 < u := mul_pos hn' ht
  have hv : u + 2 * t = ((m : ℝ) + 1) * t := by dsimp only [u]; rw [hcast]; ring
  have hw : u + t = (m : ℝ) * t := by dsimp only [u]; rw [hcast]; ring
  have hN := auxiliaryCubic_pos hu ht ht₁ (hv.trans_lt hcut) (x := lam) (by
    rw [hv]
    simpa only [u, hcast] using hrat)
  rw [hv, hw] at hN
  -- Normalize by `a`, then factor `lam ^ n` out of the two highest powers.
  have hnorm : lam ^ (m + 2) + (1 - t) * lam ^ (m + 1) -
      (1 + ((m : ℝ) + 1) * t) * lam - (1 + (m : ℝ) * t) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ha'.ne'
    linear_combination hG - (lam ^ (m + 1) + ((m : ℝ) + 1) * lam + m) * hat
  have hlast : lam ^ n < 1 + u := by
    rw [show m + 2 = n + 3 by dsimp only [n]; omega,
      show m + 1 = n + 2 by dsimp only [n]; omega, pow_add, pow_add] at hnorm
    have hdiff : 0 < (1 + u - lam ^ n) * (lam ^ 3 + (1 - t) * lam ^ 2) := by
      nlinarith only [hN, hnorm]
    exact sub_pos.mp (pos_of_mul_pos_left hdiff (by positivity))
  -- Interpolate between exponents `0` and `n` with weights `1 - r` and `r`.
  let r : ℝ := p / (n : ℝ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr : 0 < r := div_pos hp' hn'
  have hr₁ : r ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hpm)
  have hrn : (n : ℝ) * r = p := by dsimp only [r]; field_simp
  have hmean : lam ^ p ≤ r * lam ^ n + (1 - r) := by
    simpa only [← Real.rpow_natCast_mul hlam.le, hrn, Real.rpow_natCast, Real.one_rpow, mul_one]
      using Real.geom_mean_le_arith_mean2_weighted (p₁ := lam ^ n) (p₂ := 1)
        hr.le (sub_nonneg.mpr hr₁) (by positivity) zero_le_one (by ring)
  have hpow : lam ^ p < 1 + (p : ℝ) * t := calc
    _ ≤ r * lam ^ n + (1 - r) := hmean
    _ < r * (1 + u) + (1 - r) := by gcongr
    _ = _ := by dsimp only [u]; linear_combination t * hrn
  apply Int.floor_lt.mpr
  push_cast
  nlinarith only [mul_lt_mul_of_pos_left hpow ha', congrArg ((p : ℝ) * ·) hat]

end MetaMathlibExt
