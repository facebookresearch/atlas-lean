/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring

/-! # Convexity of an exponential divided by a geometric denominator -/

@[expose] public section

namespace GeometricExponential

open Set Real

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (p d : E →ₗ[ℝ] ℝ) {k : ℝ}

private noncomputable def term (k : ℝ) (n : ℕ) (x : E) : ℝ :=
  k ^ n * exp ((p + (n : ℝ) • d) x)

private theorem hasSum_term (hk : 0 ≤ k) {x : E} (hx : k * exp (d x) < 1) :
    HasSum (fun n => term p d k n x) (exp (p x) / (1 - k * exp (d x))) := by
  convert (hasSum_geometric_of_lt_one (mul_nonneg hk (exp_pos _).le) hx).mul_left (exp (p x))
    using 1
  · funext n
    simp only [term, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, exp_add,
      exp_nat_mul, mul_pow]
    ring
  · rw [div_eq_mul_inv]

private theorem convex_term (hk : 0 ≤ k) (n : ℕ) : ConvexOn ℝ univ (term p d k n) := by
  unfold term
  simpa only [Set.preimage_univ, Function.comp_apply, smul_eq_mul] using
    (convexOn_exp.comp_linearMap (p + (n : ℝ) • d)).smul (pow_nonneg hk n)

/-- For real linear functionals `p,d` on a real module and `k ≥ 0`, the function
`exp(p(x))/(1-k exp(d(x)))` is convex on `k exp(d(x)) < 1`, including `k = 0`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–2;
the geometric-series argument is stated here for arbitrary linear functionals. -/
theorem convexOn_exp_div_one_sub_mul_exp (hk : 0 ≤ k) :
    ConvexOn ℝ {x | k * exp (d x) < 1} (fun x => exp (p x) / (1 - k * exp (d x))) := by
  have hg : ConvexOn ℝ univ (fun x => k * exp (d x)) := by
    simpa [smul_eq_mul, Function.comp_def] using (convexOn_exp.comp_linearMap d).smul hk
  have hD : Convex ℝ {x | k * exp (d x) < 1} := by simpa using hg.convex_lt 1
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  exact hasSum_le (fun n => (convex_term p d hk n).2 (mem_univ x) (mem_univ y) ha hb hab)
    (hasSum_term p d hk (hD hx hy ha hb hab))
    (((hasSum_term p d hk hx).mul_left a).add ((hasSum_term p d hk hy).mul_left b))

/-- For real linear functionals `p,d` and `k ≥ 0`, consider two points in `k exp(d(x)) < 1`
with positive interpolation weights `a,b` summing to one. Jensen's inequality for the
geometric exponential is strict if for some natural `n` with `kⁿ > 0` the functional
`p + n d` separates the two points. This also works with `k = 0` and `n = 0`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–4;
strictness of a positive summand in the geometric series. -/
theorem exp_div_one_sub_mul_exp_lt_chord (hk : 0 ≤ k) {x y : E}
    (hx : k * exp (d x) < 1) (hy : k * exp (d y) < 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {n : ℕ} (hkn : 0 < k ^ n)
    (hsep : (p + (n : ℝ) • d) x ≠ (p + (n : ℝ) • d) y) :
    exp (p (a • x + b • y)) / (1 - k * exp (d (a • x + b • y))) <
      a * (exp (p x) / (1 - k * exp (d x))) + b * (exp (p y) / (1 - k * exp (d y))) := by
  let L := p + (n : ℝ) • d
  have hs := strictConvexOn_exp.2 (mem_univ (L x)) (mem_univ (L y)) hsep ha hb hab
  have ht : term p d k n (a • x + b • y) < a * term p d k n x + b * term p d k n y := by
    change k ^ n * exp (L (a • x + b • y)) < a * (k ^ n * exp (L x)) + b * (k ^ n * exp (L y))
    rw [map_add, map_smul, map_smul]
    calc
      _ < k ^ n * (a * exp (L x) + b * exp (L y)) := mul_lt_mul_of_pos_left hs hkn
      _ = _ := by ring
  exact hasSum_lt (fun m => (convex_term p d hk m).2 (mem_univ x) (mem_univ y) ha.le hb.le hab) ht
    (hasSum_term p d hk ((convexOn_exp_div_one_sub_mul_exp p d hk).1 hx hy ha.le hb.le hab))
    (((hasSum_term p d hk hx).mul_left a).add ((hasSum_term p d hk hy).mul_left b))

end GeometricExponential
