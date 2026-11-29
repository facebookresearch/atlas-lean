/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SumIntegralComparisons
import MathlibExt.Analysis.Calculus.TrapezoidIncreasingPart
import MathlibExt.Analysis.Fourier.ParabolaCapPoisson

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.Calculus.TrapezoidIncreasingPart

/-!
# Summing the cap volumes of a reduced form

For `D > 0` and `y ≥ 0`, `∑_{n ≥ 1} (4/3)(y - Dn²/4)_+^{3/2}` is at most
`πy²/(2√D) - (2/3) y^{3/2} + √D y/8`.

## Proof

Let `h(v) = (4/3)(y - Dv²/4)_+^{3/2}`, `V = 2√(y/D)` and `c = V/√2`. For `v ≥ 0`,
`h'(v) = -Dv √(y - Dv²/4)_+`, which decreases on `[0, c]` and increases on `[c, ∞)` to `0`; so
`h' = u - w` with `u(v) = h'(max(v, c))` and `w = u - h'` continuous and nondecreasing (with `h`
extended by `h(0)` to `v < 0`). The trapezoid estimate
(`MetaMathlibExt.trapezoidal_error_le_sub_div_eight`) on `[0, N]`, `N ≥ V`, gives
`h(0)/2 + ∑_{n ≥ 1} h(n) - ∫_0^∞ h ≤ -h'(c)/8 = √D y/8`. Rescaling `v = Vu`,
`∫_0^∞ h = (4/3) y^{3/2} V ∫_0^1 (1 - u²)^{3/2} du = πy²/(2√D)`, the last integral being `3π/16`
from `(u (1 - u²)^{3/2})' = 4 (1 - u²)^{3/2} - 3 (1 - u²)^{1/2}` and `∫_0^1 √(1 - u²) = π/4`.
-/

@[expose] public section

namespace MetaMathlibExt

open Real Set intervalIntegral MeasureTheory

-- `∫_0^1 √(1 - u²) = π/4`; used for the area of a quarter ellipse.
theorem integral_sqrt_one_sub_sq_zero_one :
    ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) = π / 4 := by
  have hc : Continuous fun u : ℝ => √(1 - u ^ 2) := by fun_prop
  have h := integral_sqrt_one_sub_sq
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)] at h
  have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
    (fun u : ℝ => √(1 - u ^ 2))
  simp only [neg_sq, neg_zero] at h2
  linarith

namespace ReducedFormCapVolumes

-- `∫_0^1 (1 - u²)^{3/2} = 3π/16`, from `(u (1 - u²)^{3/2})' = 4 (1 - u²)^{3/2} - 3 (1 - u²)^{1/2}`.
private theorem integral_sqrt_one_sub_sq_pow_three :
    ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) ^ 3 = 3 * π / 16 := by
  have hc : Continuous fun u : ℝ => √(1 - u ^ 2) := by fun_prop
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => u * √(1 - u ^ 2) ^ 3)
      (√(1 - u ^ 2) ^ 3 - 3 * u ^ 2 * √(1 - u ^ 2)) u := by
    intro u hu
    have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hs : HasDerivAt (fun u : ℝ => √(1 - u ^ 2)) (1 / (2 * √(1 - u ^ 2)) * (-(2 * u))) u := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub 1
      exact (Real.hasDerivAt_sqrt hpos.ne').comp u h1
    have := (hasDerivAt_id u).mul (hs.pow 3)
    convert this using 1
    · funext v; simp
    have hsq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
    have hne : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
    simp only [id, Pi.pow_apply]
    ring
  have hF := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by fun_prop : Continuous fun u : ℝ => u * √(1 - u ^ 2) ^ 3).continuousOn hderiv
    ((by fun_prop : Continuous fun u : ℝ =>
      √(1 - u ^ 2) ^ 3 - 3 * u ^ 2 * √(1 - u ^ 2)).intervalIntegrable _ _)
  have hcongr : ∫ u in (0 : ℝ)..1, (√(1 - u ^ 2) ^ 3 - 3 * u ^ 2 * √(1 - u ^ 2)) =
      ∫ u in (0 : ℝ)..1, (4 * √(1 - u ^ 2) ^ 3 - 3 * √(1 - u ^ 2)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hsq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
    rw [show √(1 - u ^ 2) ^ 3 = √(1 - u ^ 2) * √(1 - u ^ 2) ^ 2 by ring, hsq]
    ring
  rw [hcongr, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun u : ℝ => 4 * √(1 - u ^ 2) ^ 3).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => 3 * √(1 - u ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_zero_one] at hF
  simp at hF
  linarith

-- `φ(x) = (4/3) x_+^{3/2}`, written as `∫_0^x 2 √(t_+) dt` so that it is differentiable everywhere.
private noncomputable def phi (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, 2 * √(max t 0)

private theorem continuous_two_sqrt_max : Continuous fun t : ℝ => 2 * √(max t 0) := by fun_prop

private theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (2 * √(max x 0)) x :=
  (continuous_two_sqrt_max.integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem phi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : phi x = 4 / 3 * √x ^ 3 := by
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) x, HasDerivAt (fun t => 4 / 3 * √t ^ 3) (2 * √(max t 0)) t := by
    intro t ht
    have h := ((Real.hasDerivAt_sqrt ht.1.ne').pow 3).const_mul (4 / 3 : ℝ)
    convert h using 1
    have hs : 0 < √t := Real.sqrt_pos.2 ht.1
    rw [max_eq_left ht.1.le]
    field_simp
    push_cast
    ring
  rw [phi, integral_eq_sub_of_hasDerivAt_of_le hx (by fun_prop) hderiv
    (continuous_two_sqrt_max.intervalIntegrable _ _)]
  simp

private theorem phi_of_nonpos {x : ℝ} (hx : x ≤ 0) : phi x = 0 := by
  rw [phi, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  rw [uIcc_of_ge hx] at ht
  rw [max_eq_right ht.2]
  simp

private theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  rcases le_total 0 x with hx | hx
  · rw [phi_of_nonneg hx]; positivity
  · rw [phi_of_nonpos hx]

-- `v ↦ (v_+)²` has derivative `2 v_+`.
private theorem hasDerivAt_max_sq (v : ℝ) :
    HasDerivAt (fun v : ℝ => max v 0 ^ 2) (2 * max v 0) v := by
  have hc : Continuous fun t : ℝ => 2 * max t 0 := by fun_prop
  have h := (hc.integral_hasStrictDerivAt 0 v).hasDerivAt
  convert h using 1
  funext w
  rcases le_total 0 w with hw | hw
  · rw [max_eq_left hw, intervalIntegral.integral_congr (g := fun t => 2 * t) fun t ht => by
      rw [uIcc_of_le hw] at ht; simp [max_eq_left ht.1]]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · rw [max_eq_right hw, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      rw [uIcc_of_ge hw] at ht; simp [max_eq_right ht.2]]
    norm_num

variable {D y : ℝ}

-- `h(v) = φ(y - D (v_+)²/4)`, equal to `(4/3)(y - Dv²/4)_+^{3/2}` for `v ≥ 0`.
private noncomputable def hfun (D y v : ℝ) : ℝ := phi (y - D * max v 0 ^ 2 / 4)

-- `r(v) = v_+ √(y - D (v_+)²/4)_+`, so that `h' = -D r`.
private noncomputable def rfun (D y v : ℝ) : ℝ := max v 0 * √(max (y - D * max v 0 ^ 2 / 4) 0)

private theorem continuous_rfun : Continuous (rfun D y) := by unfold rfun; fun_prop

private theorem hasDerivAt_hfun (v : ℝ) : HasDerivAt (hfun D y) (-(D * rfun D y v)) v := by
  have hg : HasDerivAt (fun v : ℝ => y - D * max v 0 ^ 2 / 4) (-(D * (2 * max v 0) / 4)) v := by
    simpa using ((hasDerivAt_max_sq v).const_mul D).div_const 4 |>.const_sub y
  have := (hasDerivAt_phi _).comp v hg
  convert this using 1
  · rfl
  rw [show rfun D y v = max v 0 * √(max (y - D * max v 0 ^ 2 / 4) 0) from rfl]
  ring

-- `p √X ≤ q √Y` from `p² X ≤ q² Y`.
private theorem mul_sqrt_le_mul_sqrt {p q X Y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p ^ 2 * X ≤ q ^ 2 * Y) : p * √X ≤ q * √Y := by
  rw [← Real.sqrt_sq hp, ← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

-- `r` is nondecreasing on `(-∞, c]`, `c² = 2y/D`.
private theorem rfun_mono_le (hD : 0 < D) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ^ 2 = 2 * y / D) {a b : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) : rfun D y a ≤ rfun D y b := by
  unfold rfun
  have ha' : 0 ≤ max a 0 := le_max_right _ _
  have hab' : max a 0 ≤ max b 0 := max_le_max hab le_rfl
  have hbc' : max b 0 ≤ c := max_le hbc hc0
  have hDc : D * c ^ 2 = 2 * y := by rw [hc]; field_simp
  have hb2 : max b 0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (ha'.trans hab') hbc' 2
  have ha2 : max a 0 ^ 2 ≤ max b 0 ^ 2 := pow_le_pow_left₀ ha' hab' 2
  have hXb : 0 ≤ y - D * max b 0 ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hb2 hD.le]
  have hXa : 0 ≤ y - D * max a 0 ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left ha2 hD.le]
  rw [max_eq_left hXa, max_eq_left hXb]
  refine mul_sqrt_le_mul_sqrt ha' (ha'.trans hab') ?_
  have h2 : D * (max a 0 ^ 2 + max b 0 ^ 2) ≤ 4 * y := by
    nlinarith [mul_le_mul_of_nonneg_left hb2 hD.le, mul_le_mul_of_nonneg_left ha2 hD.le]
  nlinarith [mul_nonneg (sub_nonneg.2 ha2)
    (by linarith : (0 : ℝ) ≤ 4 * y - D * (max a 0 ^ 2 + max b 0 ^ 2))]

-- `r` is nonincreasing on `[c, ∞)`.
private theorem rfun_anti_ge (hD : 0 < D) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ^ 2 = 2 * y / D) {a b : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) : rfun D y b ≤ rfun D y a := by
  have ha : 0 ≤ a := hc0.trans hca
  have hb : 0 ≤ b := ha.trans hab
  simp only [rfun, max_eq_left ha, max_eq_left hb]
  rcases le_total (y - D * b ^ 2 / 4) 0 with hXb | hXb
  · rw [max_eq_right hXb, Real.sqrt_zero, mul_zero]; positivity
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  have hXa : 0 ≤ y - D * a ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hab2 hD.le]
  rw [max_eq_left hXa, max_eq_left hXb]
  refine mul_sqrt_le_mul_sqrt hb ha ?_
  have hDc : D * c ^ 2 = 2 * y := by rw [hc]; field_simp
  have hca2 : c ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hc0 hca 2
  have h2 : 4 * y ≤ D * (a ^ 2 + b ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hca2 hD.le, mul_le_mul_of_nonneg_left hab2 hD.le]
  nlinarith [mul_nonneg (sub_nonneg.2 hab2) (by linarith : (0 : ℝ) ≤ D * (a ^ 2 + b ^ 2) - 4 * y)]

-- `∫_0^V G = V ∫_0^1 G(Vu)` for `V > 0`.
private theorem integral_zero_V {G : ℝ → ℝ} {V : ℝ} (hV : 0 < V) :
    ∫ v in (0 : ℝ)..V, G v = V * ∫ u in (0 : ℝ)..1, G (V * u) := by
  rw [intervalIntegral.integral_comp_mul_left G hV.ne', smul_eq_mul, mul_zero, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]

private theorem hfun_of_nonneg {v : ℝ} (hv : 0 ≤ v) : hfun D y v = phi (y - D * v ^ 2 / 4) := by
  rw [hfun, max_eq_left hv]

-- Rescaling `v = V u` with `D V² = 4y`: `y - D (Vu)²/4 = y (1 - u²)`.
private theorem rescale {V u : ℝ} (hV : D * V ^ 2 = 4 * y) :
    y - D * (V * u) ^ 2 / 4 = y * (1 - u ^ 2) := by
  have : D * (V * u) ^ 2 = 4 * y * u ^ 2 := by rw [mul_pow, ← mul_assoc, hV]
  rw [this]; ring

private theorem sqrt_div_mul_sqrt_pow_three (hD : 0 < D) (hy : 0 ≤ y) :
    √(y / D) * √y ^ 3 = y ^ 2 / √D := by
  rw [Real.sqrt_div' _ hD.le, div_mul_eq_mul_div,
    show √y * √y ^ 3 = (√y ^ 2) ^ 2 by ring, Real.sq_sqrt hy]

-- `∫_0^N h = πy²/(2√D)` for `N ≥ V = 2√(y/D)`.
private theorem integral_hfun (hD : 0 < D) (hy : 0 < y) {N : ℝ} (hN : 2 * √(y / D) ≤ N) :
    ∫ v in (0 : ℝ)..N, hfun D y v = π * y ^ 2 / (2 * √D) := by
  set V := 2 * √(y / D) with hVdef
  have hV : 0 < V := by positivity
  have hDV : D * V ^ 2 = 4 * y := by
    rw [hVdef, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  have hc : Continuous (hfun D y) :=
    continuous_iff_continuousAt.2 fun v => (hasDerivAt_hfun v).continuousAt
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 V) (hc.intervalIntegrable V N)]
  have hzero : ∫ v in V..N, hfun D y v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_]
    · simp
    rw [uIcc_of_le hN] at hv
    have hv2 : V ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hV.le hv.1 2
    rw [hfun_of_nonneg (hV.le.trans hv.1), phi_of_nonpos (by nlinarith)]
  rw [hzero, add_zero, integral_zero_V hV,
    intervalIntegral.integral_congr (g := fun u => 4 / 3 * √y ^ 3 * √(1 - u ^ 2) ^ 3)
      fun u hu => ?_]
  · rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_pow_three, hVdef]
    have key : √(y / D) * √y ^ 3 * √D = y ^ 2 := by
      rw [sqrt_div_mul_sqrt_pow_three hD hy.le]
      field_simp
    field_simp
    linear_combination 16 * key
  rw [uIcc_of_le zero_le_one] at hu
  simp only
  rw [hfun_of_nonneg (mul_nonneg hV.le hu.1), rescale hDV,
    phi_of_nonneg (mul_nonneg hy.le (by nlinarith [hu.1, hu.2])), Real.sqrt_mul hy.le]
  ring

-- The trapezoid estimate for `h` on `[0, N]`, `N ≥ V`.
private theorem sum_hfun_le (hD : 0 < D) (hy : 0 < y) {M : ℕ} (hM : 2 * √(y / D) ≤ (M : ℝ) + 1) :
    ∑ k ∈ Finset.range (M + 1), hfun D y ((k : ℝ) + 1) ≤
      π * y ^ 2 / (2 * √D) - 2 / 3 * √y ^ 3 + √D * y / 8 := by
  set c := √(2 * y / D) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 2 * y / D := Real.sq_sqrt (by positivity)
  set N : ℕ := M + 1 with hNdef
  have hNV : 2 * √(y / D) ≤ (N : ℝ) := by rw [hNdef]; push_cast; exact hM
  have hDN : y ≤ D * (N : ℝ) ^ 2 / 4 := by
    have h1 : (2 * √(y / D)) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hNV 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have : 4 * (y / D) * D = 4 * y := by field_simp
    nlinarith
  have hcN : c ≤ N := by
    rw [hcdef]
    refine (Real.sqrt_le_sqrt (by
      have : 2 * y / D ≤ 4 * (y / D) := by
        rw [show 4 * (y / D) = 4 * y / D by ring]
        exact div_le_div_of_nonneg_right (by linarith) hD.le
      exact this)).trans ?_
    rw [show 4 * (y / D) = 2 ^ 2 * (y / D) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    exact hNV
  -- the decomposition `h' = u - w`
  set u : ℝ → ℝ := fun v => -(D * rfun D y (max v c)) with hu
  set w : ℝ → ℝ := fun v => D * rfun D y v - D * rfun D y (max v c) with hw
  have hhw : ∀ v, HasDerivAt (hfun D y) (u v - w v) v := fun v => by
    convert hasDerivAt_hfun (D := D) (y := y) v using 1
    simp only [hu, hw]; ring
  have hucont : Continuous u := by
    simp only [hu]
    exact (continuous_rfun.comp (continuous_id.max continuous_const)).const_mul D |>.neg
  have hwcont : Continuous w := by
    simp only [hw]
    exact (continuous_rfun.const_mul D).sub
      ((continuous_rfun.comp (continuous_id.max continuous_const)).const_mul D)
  have humono : Monotone u := fun a b hab => by
    simp only [hu, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (rfun_anti_ge hD hc0 hc2 (le_max_right _ _)
      (max_le_max hab le_rfl)) hD.le
  have hwmono : Monotone w := fun a b hab => by
    simp only [hw, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    rcases le_total b c with hbc | hcb
    · rw [max_eq_right (hab.trans hbc), max_eq_right hbc]
      linarith [rfun_mono_le (D := D) (y := y) hD hc0 hc2 hab hbc]
    rcases le_total a c with hac | hca
    · rw [max_eq_right hac, max_eq_left hcb, sub_self]
      linarith [rfun_mono_le (D := D) (y := y) hD hc0 hc2 hac le_rfl]
    · rw [max_eq_left hca, max_eq_left hcb, sub_self, sub_self]
  have htrap := trapezoidal_error_le_sub_div_eight hhw hucont hwcont humono hwmono 0 N
  -- the values of `u`
  have huN : u (0 + N) = 0 := by
    simp only [hu, zero_add, max_eq_left hcN, rfun, max_eq_left (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
      max_eq_right (by linarith : y - D * (N : ℝ) ^ 2 / 4 ≤ 0), Real.sqrt_zero, mul_zero, neg_zero]
  have hu0 : u 0 = -(√D * y) := by
    have hX : y - D * c ^ 2 / 4 = y / 2 := by rw [hc2]; field_simp; ring
    simp only [hu, max_eq_right hc0, rfun, max_eq_left hc0, hX,
      max_eq_left (by positivity : 0 ≤ y / 2)]
    have hsD : 0 < √D := Real.sqrt_pos.2 hD
    have h1 : √(2 * y / D) * √(y / 2) = y / √D := by
      rw [← Real.sqrt_mul (by positivity), show 2 * y / D * (y / 2) = y ^ 2 / D by field_simp,
        Real.sqrt_div' _ hD.le, Real.sqrt_sq hy.le]
    rw [hcdef, h1, neg_inj, mul_div_assoc', div_eq_iff hsD.ne',
      show √D * y * √D = (√D * √D) * y by ring, Real.mul_self_sqrt hD.le, mul_comm]
  rw [huN, hu0] at htrap
  -- unfold the trapezoid rule
  have hNpos : (N : ℝ) ≠ 0 := by rw [hNdef]; positivity
  have hhN : hfun D y N = 0 := by
    rw [hfun_of_nonneg (Nat.cast_nonneg N), phi_of_nonpos (by linarith)]
  have hh0 : hfun D y 0 = 4 / 3 * √y ^ 3 := by
    rw [hfun_of_nonneg le_rfl, show y - D * 0 ^ 2 / 4 = y by ring, phi_of_nonneg hy.le]
  have hint := integral_hfun hD hy hNV
  rw [trapezoidal_error, trapezoidal_integral, zero_add, sub_zero, div_self hNpos, one_mul, hint,
    hhN, hh0] at htrap
  have hsum : ∑ k ∈ Finset.range (N - 1), hfun D y (0 + (k + 1) * (N : ℝ) / N) =
      ∑ k ∈ Finset.range (M + 1), hfun D y ((k : ℝ) + 1) := by
    rw [Finset.sum_range_succ, show N - 1 = M by omega]
    have : hfun D y ((M : ℝ) + 1) = 0 := by rw [← hhN, hNdef]; push_cast; rfl
    rw [this, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zero_add, mul_div_assoc, div_self hNpos, mul_one]
  rw [hsum] at htrap
  linarith

-- `h(v) = (4/3)(y - Dv²/4)_+^{3/2}` for `v ≥ 0`.
private theorem hfun_eq {v : ℝ} (hv : 0 ≤ v) :
    hfun D y v = 4 / 3 * √(max (y - D * v ^ 2 / 4) 0) ^ 3 := by
  rw [hfun_of_nonneg hv]
  rcases le_total 0 (y - D * v ^ 2 / 4) with h | h
  · rw [phi_of_nonneg h, max_eq_left h]
  · rw [phi_of_nonpos h, max_eq_right h, Real.sqrt_zero]; ring

end ReducedFormCapVolumes

open ReducedFormCapVolumes

/-- **Summing the cap volumes of a reduced form.** For `D > 0` and `y ≥ 0`,
$$\sum_{n \ge 1} \frac43 \Bigl(y - \frac{D n^2}{4}\Bigr)_+^{3/2} \le \frac{\pi y^2}{2\sqrt D}
  - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8},$$
where `x_+ = max x 0`. Here `n ≥ 1` is written `k + 1` for `k : ℕ`, and `x^{3/2}` is `√x ^ 3`.

Source: recomputed (the trapezoid estimate for `(4/3)(y - Dv²/4)_+^{3/2}`); it is part of the sum
over the rows in the proof of Oesterlé's first example, *Nombres de classes des corps quadratiques
imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1)
(p. 316), whose proof the exposé defers to the announced article [Oe]. -/
theorem tsum_four_thirds_sqrt_max_pow_three_le {D y : ℝ} (hD : 0 < D) (hy : 0 ≤ y) :
    ∑' k : ℕ, 4 / 3 * √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 ≤
      π * y ^ 2 / (2 * √D) - 2 / 3 * √y ^ 3 + √D * y / 8 := by
  rcases hy.eq_or_lt with rfl | hy
  · have : ∀ k : ℕ, 4 / 3 * √(max (0 - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 = 0 := fun k => by
      have hk : 0 < D * ((k : ℝ) + 1) ^ 2 := by positivity
      rw [max_eq_right (by linarith),
        Real.sqrt_zero]
      ring
    rw [tsum_congr this, tsum_zero]
    simp
  set M := ⌈2 * √(y / D)⌉₊
  have hM : 2 * √(y / D) ≤ (M : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have hvanish : ∀ k ∉ Finset.range (M + 1),
      4 / 3 * √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hk' : (M : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h1 : (2 * √(y / D)) ^ 2 < ((k : ℝ) + 1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h2 : 4 * y < D * ((k : ℝ) + 1) ^ 2 := by
      have := mul_lt_mul_of_pos_left h1 hD
      rwa [show D * (2 ^ 2 * (y / D)) = 4 * y by field_simp; ring] at this
    rw [max_eq_right (by linarith), Real.sqrt_zero]
    ring
  rw [tsum_eq_sum hvanish]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => (hfun_eq (by positivity)).symm)
    (sum_hfun_le hD hy hM)

end MetaMathlibExt
