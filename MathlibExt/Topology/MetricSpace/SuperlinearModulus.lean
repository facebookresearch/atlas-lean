/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constancy under a superlinear increment bound

Dividing an increment of order greater than one by its argument gives a quantity tending to
zero. For metric-valued maps on intervals this argument applies to the real-valued distance
to any fixed image point; it requires no vector-space structure on the target.
-/

public section

open Set Filter Topology
open scoped NNReal

namespace Real

/-- **A superlinear increment estimate at a point gives relative derivative zero.**
Let $f:\mathbb R\to E$ take values in a real normed space, let $S\subseteq\mathbb R$, and fix
$x\in\mathbb R$, $K\ge0$ and $r>1$. If $\|f(y)-f(x)\|\le K|y-x|^r$ for all sufficiently
nearby $y\in S$ distinct from $x$, then $f$ has derivative zero at $x$ relative to $S$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.5 (posed as an exercise), p. 169, suggests computing the derivative for a global
quadratic bound; the local relative statement for a normed target and arbitrary exponent greater
than one is derived here. -/
theorem hasDerivWithinAt_zero_of_superlinear_increments {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} {x r : ℝ} {K : ℝ≥0} (hr : 1 < r)
    (h : ∀ᶠ y in 𝓝[s \ {x}] x, ‖f y - f x‖ ≤ K * |y - x| ^ r) :
    HasDerivWithinAt f 0 s x := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply squeeze_zero_norm' (a := fun y : ℝ => (K : ℝ) * |y - x| ^ (r - 1))
  · filter_upwards [h, self_mem_nhdsWithin] with y hy hym
    have hne : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hym.2)
    rw [slope_def_module, norm_smul, norm_inv, norm_eq_abs, rpow_sub_one hne]
    calc
      _ ≤ |y - x|⁻¹ * (K * |y - x| ^ r) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by ring
  · have hc : Continuous (fun y : ℝ => (K : ℝ) * |y - x| ^ (r - 1)) :=
      continuous_const.mul ((continuous_rpow_const (sub_pos.mpr hr).le).comp
        (continuous_id.sub continuous_const).abs)
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [sub_self, abs_zero, zero_rpow (sub_pos.mpr hr).ne', mul_zero] using
      hc.continuousAt.tendsto (x := x)

end Real

/-- **Hölder maps of exponent greater than one are constant on real intervals.**
Let $S$ be an interval in $\mathbb R$ and $f:S\to Y$ a map into a metric space. Suppose that
$d(f(x),f(y))\le K|x-y|^r$ on $S$ for some $K\ge0$ and $r>1$. The image of $S$ contains at
most one point. No differentiability of $f$ is assumed.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.5 (posed as an exercise), p. 169, treats a real-valued function on the line with a
quadratic bound; the interval, metric target and general exponent are derived here. -/
theorem HolderOnWith.subsingleton_image_of_one_lt {Y : Type*} [MetricSpace Y] {s : Set ℝ}
    (hs : s.OrdConnected) {f : ℝ → Y} {K r : ℝ≥0} (hf : HolderOnWith K r f s) (hr : 1 < r) :
    (f '' s).Subsingleton := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  let g (t : ℝ) := dist (f t) (f x)
  have hd (z : ℝ) (hz : z ∈ s) : HasDerivWithinAt g 0 s z := by
    apply Real.hasDerivWithinAt_zero_of_superlinear_increments (K := K) (r := (r : ℝ))
      (by exact_mod_cast hr)
    filter_upwards [self_mem_nhdsWithin] with w hw
    change ‖dist (f w) (f x) - dist (f z) (f x)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_dist_sub_le _ _ _).trans (hf.dist_le hw.1 hz)
  have he := (hs.convex (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (fun _ _ => by simp) hx hy
  have hzero : g y - g x = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using he)
  exact (dist_eq_zero.mp (by simpa [g] using hzero : dist (f y) (f x) = 0)).symm

namespace Real

/-- **A global quadratic increment bound forces a real function to be constant.**
If $|f(x)-f(y)|\le|x-y|^2$ for all real $x,y$, then there exists a real number $c$ such that
$f(x)=c$ for every $x\in\mathbb R$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.5, p. 169. -/
theorem exists_eq_const_of_quadratic_increment_bound {f : ℝ → ℝ}
    (h : ∀ x y, |f x - f y| ≤ |x - y| ^ 2) : ∃ c : ℝ, ∀ x, f x = c := by
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    apply hasDerivWithinAt_univ.mp
    apply hasDerivWithinAt_zero_of_superlinear_increments (K := 1) (r := 2) (by norm_num)
    exact Eventually.of_forall fun y => by simpa [Real.norm_eq_abs, rpow_two] using h y x
  exact ⟨f 0, fun x => is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x 0⟩

end Real
