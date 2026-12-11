/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# The signs on the two sides of a zero hyperplane

One positive transverse derivative provides sample values on opposite sides. Continuity and
the absence of other zeros then propagate the two signs over the entire open half-spaces.
-/

public section

open Set Filter
open scoped Topology Gradient

namespace OrientedZeroHyperplane

/-- **Opposite signs immediately on either side of a transverse zero.**
Let $g:\mathbb R\to\mathbb R$ vanish at zero and have strictly positive derivative there.
Then $g(t)>0$ for all sufficiently small positive $t$ and $g(t)<0$ for all sufficiently small
negative $t$.

Source: The planar sign problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.8, p. 45.
This local one-dimensional step, requiring differentiability only at zero, is derived here. -/
theorem sign_near_transverse_zero {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (hg₀ : g 0 = 0) (hd : 0 < d) : (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t) ∧
      ∀ᶠ t in 𝓝[<] (0 : ℝ), g t < 0 := by
  constructor
  · filter_upwards [hg.tendsto_slope_zero_right.eventually_const_lt hd, self_mem_nhdsWithin]
      with t ht hpos
    simp only [zero_add, hg₀, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (show 0 ≤ t from le_of_lt hpos))
  · filter_upwards [hg.tendsto_slope_zero_left.eventually_const_lt hd, self_mem_nhdsWithin]
      with t ht hneg
    simp only [zero_add, hg₀, sub_zero, smul_eq_mul] at ht
    by_contra! hn
    have ht0 : t ≤ 0 := le_of_lt hneg
    exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0) hn)

/-- **A transverse derivative orients the zero hyperplane of a continuous function.**
Suppose $f:E\to\mathbb R$ is continuous on a real normed space and its zero set is the
kernel of a continuous linear functional $L$. If for some $v$ with $L(v)>0$ the restriction
$t\mapsto f(tv)$ has strictly positive derivative at zero, then $f$ is positive throughout
$L>0$ and negative throughout $L<0$. Full differentiability of $f$ is not required.

Source: The Euclidean plane case with prescribed gradient is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.8, p. 45. The
functional formulation for real normed spaces using a single line derivative is derived here. -/
theorem signs_on_half_spaces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) (L : E →L[ℝ] ℝ) (hzero : ∀ z, f z = 0 ↔ L z = 0)
    {v : E} {d : ℝ} (hv : 0 < L v) (hD : HasDerivAt (fun t : ℝ => f (t • v)) d 0)
    (hd : 0 < d) : (∀ z, 0 < L z → 0 < f z) ∧ ∀ z, L z < 0 → f z < 0 := by
  have hz : f (0 : E) = 0 := (hzero 0).mpr (map_zero L)
  obtain ⟨hp, hn⟩ := sign_near_transverse_zero hD (by simpa using hz) hd
  have hP : IsPreconnected {z | 0 < L z} :=
    (convex_halfSpace_gt L.toLinearMap.isLinear 0).isPreconnected
  have hN : IsPreconnected {z | L z < 0} :=
    (convex_halfSpace_lt L.toLinearMap.isLinear 0).isPreconnected
  constructor
  · intro z hzpos
    have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hft⟩ := (hside.and hp).exists
    have hlt : 0 < L (t • v) := by rw [map_smul, smul_eq_mul]; exact mul_pos ht hv
    by_contra! hle
    obtain ⟨w, hw, hw₀⟩ := hP.intermediate_value hzpos hlt hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f z) (f (t • v)) from ⟨hle, hft.le⟩)
    exact (show 0 < L w from hw).ne' ((hzero w).mp hw₀)
  · intro z hzneg
    have hside : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, hft⟩ := (hside.and hn).exists
    have hlt : L (t • v) < 0 := by rw [map_smul, smul_eq_mul]; exact mul_neg_of_neg_of_pos ht hv
    by_contra! hle
    obtain ⟨w, hw, hw₀⟩ := hN.intermediate_value hlt hzneg hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (t • v)) (f z) from ⟨hft.le, hle⟩)
    exact (show L w < 0 from hw).ne ((hzero w).mp hw₀)

/-- **Positive above and negative below the horizontal zero line.**
Suppose $f:\mathbb R^2\to\mathbb R$ is differentiable everywhere, $f(x,y)=0$ exactly when
$y=0$, and $\nabla f(0,0)=(0,1)$. Then $f(x,y)>0$ whenever $y>0$, and $f(x,y)<0$ whenever
$y<0$.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.3, Exercise 8.3.8, p. 45. -/
theorem signs_of_vertical_gradient {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Differentiable ℝ f)
    (hz : ∀ p, f p = 0 ↔ p 1 = 0) (hg : ∇ f 0 = EuclideanSpace.single 1 1) :
    (∀ p, 0 < p 1 → 0 < f p) ∧ ∀ p, p 1 < 0 → f p < 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hv : v 1 = 1 := by simp [v]
  have hder : fderiv ℝ f 0 v = 1 := by
    rw [← inner_gradient_left, hg, EuclideanSpace.inner_single_left]; simp [hv]
  have hD := (hf 0).hasFDerivAt.hasLineDerivAt v
  rw [hder] at hD
  apply signs_on_half_spaces hf.continuous (EuclideanSpace.proj 1) hz (v := v) (d := 1)
  · change 0 < v 1; rw [hv]; exact zero_lt_one
  · simpa only [HasLineDerivAt, zero_add] using hD
  · exact zero_lt_one

end OrientedZeroHyperplane
