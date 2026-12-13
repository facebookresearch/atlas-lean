/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Secant slopes for the critical dyadic dilation equation

For a bounded solution of $F(x)=g(x)+F(2x)/2$, each dyadic annulus of increments selects
a finite sum of derivatives along the doubling orbit. Their discrepancy is uniformly bounded
when the derivative of $g$ is Lipschitz.
-/

public section

open Set Filter Finset
open scoped Topology NNReal

namespace MathlibExt.DyadicSecants

local macro "Q(" f:term "," x:term "," h:term ")" : term => `((($f ($x + $h)) - $f $x) / $h)
local macro "A(" g:term "," x:term "," m:term ")" : term =>
  `(∑ k ∈ Finset.range $m, $g ((2 : ℝ) ^ k * $x))

private lemma tangent {g d : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (d x) x) {K : ℝ≥0}
    (hd : LipschitzWith K d) (x h : ℝ) (hh : h ≠ 0) : |Q(g,x,h) - d x| ≤ K * |h| := by
  have H := (convex_uIcc x (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y ↦ g y - y * d x) (f' := fun y ↦ d y - d x)
    (fun y _ ↦ by
      simpa only [id_eq, Pi.sub_def, one_mul] using
        ((hg y).sub ((hasDerivAt_id y).mul_const (d x))).hasDerivWithinAt)
    (C := K * |h|) (fun y hy ↦ by
      have h₁ := hd.dist_le_mul y x
      have h₂ := Real.dist_le_of_mem_uIcc hy (left_mem_uIcc (a := x) (b := x+h))
      rw [dist_comm x (x+h), Real.dist_eq (x+h) x, add_sub_cancel_left] at h₂
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ K.coe_nonneg)) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at H
  rw [div_sub' hh, abs_div, div_le_iff₀ (abs_pos.mpr hh)]
  convert H using 2; ring

/-- **Dyadic secants stay within a uniform error of a finite doubling-orbit sum.**
Suppose $F:\mathbb R\to\mathbb R$ is bounded by $B$ in absolute value and satisfies
$F(x)=g(x)+F(2x)/2$, where $g$ has $K$-Lipschitz derivative $d$. Whenever
$1/2\le 2^m|h|\le1$, the secant $(F(x+h)-F(x))/h$ differs from
$\sum_{k=0}^{m-1}d(2^kx)$ by at most $K+4B$, uniformly in the base point $x$.

Source: proved here. -/
theorem secant_orbit_sum_bound {F g d : ℝ → ℝ} {B : ℝ} {K : ℝ≥0}
    (hB : ∀ z, |F z| ≤ B) (hF : ∀ z, F z = g z + F (2 * z) / 2)
    (hg : ∀ z, HasDerivAt g (d z) z) (hd : LipschitzWith K d) (x h : ℝ) (m : ℕ)
    (lo : 1 / 2 ≤ (2 : ℝ) ^ m * |h|) (hi : (2 : ℝ) ^ m * |h| ≤ 1) :
    |(F (x + h) - F x) / h - ∑ k ∈ range m, d (2 ^ k * x)| ≤ K + 4 * B := by
  have hh : h ≠ 0 := by rintro rfl; simp at lo; linarith
  have step (y t : ℝ) (ht : t ≠ 0) : Q(F,y,t) = Q(g,y,t) + Q(F,2*y,2*t) := by
    conv_lhs => rw [hF (y+t), hF y, mul_add]
    field_simp; ring
  have telesc (n : ℕ) :
      |Q(F,x,h) - A(d,x,n) - Q(F,2^n*x,2^n*h)| ≤ K * (2^n-1) * |h| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := tangent hg hd ((2 : ℝ)^n*x) (2^n*h) (mul_ne_zero (by positivity) hh)
      have e : Q(F,x,h) - A(d,x,n+1) - Q(F,2^(n+1)*x,2^(n+1)*h) =
          (Q(F,x,h) - A(d,x,n) - Q(F,2^n*x,2^n*h)) + (Q(g,2^n*x,2^n*h) - d (2^n*x)) := by
        rw [Finset.sum_range_succ, step (2^n*x) (2^n*h) (by positivity)]
        simp only [pow_succ]; ring_nf
      rw [e]; apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^n)] at t
      rw [pow_succ]; linarith
  have tail : |Q(F,2^m*x,2^m*h)| ≤ 4*B := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^m),
      div_le_iff₀ (mul_pos (by positivity) (abs_pos.mpr hh))]
    have a := abs_sub (F (2^m*x + 2^m*h)) (F (2^m*x))
    have bpos := (abs_nonneg _).trans (hB x)
    nlinarith [hB (2^m*x+2^m*h), hB (2^m*x), mul_nonneg bpos (sub_nonneg.mpr lo)]
  have t := telesc m
  have a := abs_sub_le (Q(F,x,h) - A(d,x,m)) (Q(F,2^m*x,2^m*h)) 0
  simp only [sub_zero] at a
  nlinarith [mul_nonneg K.coe_nonneg (abs_nonneg h), mul_le_mul_of_nonneg_left hi K.coe_nonneg]

/-- **Infinite upward secant slope is equivalent to divergence of the doubling-orbit sums.**
Let a bounded real function satisfy $F(x)=g(x)+F(2x)/2$ with $g$ differentiable and its
derivative $d$ Lipschitz. At any point $x$, the secants $(F(x+h)-F(x))/h$ tend to positive
infinity as nonzero $h$ approaches zero from either side if and only if the partial sums of
$d(2^k x)$ tend to positive infinity.

Source: proved here. -/
theorem secant_tendsto_atTop_iff {F g d : ℝ → ℝ} {B : ℝ} {K : ℝ≥0}
    (hB : ∀ z, |F z| ≤ B) (hF : ∀ z, F z = g z + F (2 * z) / 2)
    (hg : ∀ z, HasDerivAt g (d z) z) (hd : LipschitzWith K d) (x : ℝ) :
    Tendsto (fun h ↦ (F (x + h) - F x) / h) (𝓝[≠] 0) atTop ↔
      Tendsto (fun m ↦ ∑ k ∈ range m, d (2 ^ k * x)) atTop atTop := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have invr (n : ℕ) : (2 : ℝ)^n * r n = 1 := by dsimp [r]; rw [← mul_pow]; norm_num
  have est := secant_orbit_sum_bound hB hF hg hd x
  constructor
  · intro H
    have rt : Tendsto r atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        .of_forall (fun n ↦ (hr n).ne')⟩
    apply tendsto_atTop.mpr; intro b
    filter_upwards [(H.comp rt).eventually_ge_atTop (b+K+4*B)] with n hn
    have e := est (r n) n (by rw [abs_of_pos (hr n), invr]; norm_num)
      (by rw [abs_of_pos (hr n), invr])
    change b + K + 4*B ≤ Q(F,x,r n) at hn
    linarith [(abs_le.mp e).2]
  · intro H; apply tendsto_atTop.mpr; intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp (H.eventually_ge_atTop (b+K+4*B))
    apply Metric.mem_nhdsWithin_iff.mpr; refine ⟨r N, hr N, ?_⟩
    intro h hh
    have hlt : |h| < r N := by simpa [Metric.mem_ball, Real.dist_eq] using hh.1
    have hpos := abs_pos.mpr (show h ≠ 0 from hh.2)
    have hle : |h| ≤ 1 := hlt.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨n, hl, hu⟩ := exists_nat_pow_near_of_lt_one hpos hle (by norm_num : 0 < (1/2 : ℝ))
      (by norm_num)
    have hn : N ≤ n := by
      by_contra! hn
      have h' : r N ≤ r (n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have a : 1/2 ≤ (2 : ℝ)^n * |h| := by
      have aux := mul_le_mul_of_nonneg_left hl.le (by positivity : (0 : ℝ) ≤ 2^n)
      rw [pow_succ, ← mul_assoc] at aux
      change (2 : ℝ)^n * r n * (1/2) ≤ 2^n * |h| at aux
      rwa [invr, one_mul] at aux
    have c : (2 : ℝ)^n * |h| ≤ 1 := (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (invr n)
    have e := est h n a c
    change b ≤ Q(F,x,h); linarith [hN n hn, (abs_le.mp e).1]

/-- **The dyadic sine series has opposite infinite slopes at zero and at one third of π.**
For $S(x)=\sum_{j\ge1}2^{-j}\sin(2^jx)$, the two-sided secant quotient at zero tends to
positive infinity. At $x=\pi/3$ the two-sided secant quotient tends to negative infinity.

Source: proved here. -/
theorem dyadic_sine_opposite_infinite_slopes :
    let S (x : ℝ) := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.sin (2 ^ (k + 1) * x)
    Tendsto (fun h ↦ (S h - S 0) / h) (𝓝[≠] 0) atTop ∧
      Tendsto (fun h ↦ (S (Real.pi / 3 + h) - S (Real.pi / 3)) / h) (𝓝[≠] 0) atBot := by
  let T (x : ℝ) (k : ℕ) := (1/2 : ℝ)^(k+1) * Real.sin (2^(k+1)*x)
  let S (x : ℝ) := ∑' k, T x k
  let g (x : ℝ) := Real.sin (2*x) / 2
  let d (x : ℝ) := Real.cos (2*x)
  have geom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have bound (x : ℝ) (k : ℕ) : ‖T x k‖ ≤ (1/2 : ℝ)^k := by
    rw [Real.norm_eq_abs, show |T x k| = _ from abs_mul _ _, abs_of_pos (by positivity)]
    calc _ ≤ (1/2 : ℝ)^(k+1) := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
         _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hB (x : ℝ) : |S x| ≤ 2 := by
    have H := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (bound x) geom)).trans (Summable.tsum_le_tsum (bound x)
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (bound x) geom) geom)
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)] at H
    change |∑' k, T x k| ≤ 2; rw [Real.norm_eq_abs] at H; norm_num at H; exact H
  have hF (x : ℝ) : S x = g x + S (2*x)/2 := by
    have e (k : ℕ) : T x (k+1) = (1/2) * T (2*x) k := by
      dsimp [T]; rw [pow_succ (1/2 : ℝ) (k+1), pow_succ (2 : ℝ) (k+1)]; ring_nf
    change (∑' k, T x k) = _
    rw [(geom.of_norm_bounded (bound x)).tsum_eq_zero_add]; simp_rw [e]
    rw [tsum_mul_left]; simp [T, g, S]; ring
  have hg (x : ℝ) : HasDerivAt g (d x) x := by
    simpa [g, d] using (((hasDerivAt_id x).const_mul 2).sin.div_const 2)
  have hd : LipschitzWith 2 d := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    calc
      dist (d x) (d y) ≤ dist (2*x) (2*y) := by
        simpa [d] using Real.lipschitzWith_cos.dist_le_mul (2*x) (2*y)
      _ = _ := by simp only [Real.dist_eq, ← mul_sub, abs_mul]; norm_num
  constructor
  · change Tendsto (fun h ↦ (S h - S 0)/h) _ _
    simpa only [zero_add] using (secant_tendsto_atTop_iff hB hF hg hd 0).2 (by
      simpa [d] using (tendsto_natCast_atTop_atTop (R := ℝ)))
  · let x := Real.pi/3
    have orbit (n : ℕ) : d (2^n*x) = -1/2 := by
      induction n with
      | zero => norm_num [d, x, Real.cos_two_mul, Real.cos_pi_div_three]
      | succ n ih =>
        change Real.cos (2*(2^(n+1)*x)) = _
        rw [show (2 : ℝ)*(2^(n+1)*x) = 2*(2*(2^n*x)) by ring, Real.cos_two_mul]
        change 2 * d (2^n*x) ^ 2 - 1 = _; rw [ih]; norm_num
    have hF' (z : ℝ) : -S z = -g z + (-S (2*z))/2 := by rw [hF z]; ring
    have H := (secant_tendsto_atTop_iff (F := -S) (g := -g) (d := -d)
      (fun z ↦ by simpa using hB z) hF' (fun z ↦ (hg z).neg) hd.neg x).2 (by
        simpa [orbit, div_eq_mul_inv] using
          (Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
            (tendsto_natCast_atTop_atTop (R := ℝ))))
    apply tendsto_neg_atTop_iff.mp
    convert H using 2; simp only [Pi.neg_apply]; ring

end MathlibExt.DyadicSecants
