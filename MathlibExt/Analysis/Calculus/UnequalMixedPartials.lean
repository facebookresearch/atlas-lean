/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A function with unequal mixed partial derivatives

The first coordinate derivative is a bounded rational factor times the second coordinate.
This controls it at the origin, where a direct quotient rule cannot be used. Transposition
changes the sign of the function and supplies the corresponding second-coordinate formulas.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace UnequalMixedPartials

/-- **A planar function for comparing the two orders of differentiation.**
Set $F(x,y)=xy(x^2-y^2)/(x^2+y^2)$ off the origin and $F(0,0)=0$.

Source: the function defined in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.6,
Exercise 8.6.2, p. 62 (posed there as an exercise). -/
noncomputable def exampleFun (x y : ℝ) : ℝ := x*y*(x^2-y^2)/(x^2+y^2)

private noncomputable def factor (x y : ℝ) : ℝ :=
  (x^2-y^2)/(x^2+y^2) + 4*x^2*y^2/(x^2+y^2)^2

private lemma den_ne {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : x^2 + y^2 ≠ 0 := by
  rcases h with h | h <;> positivity

private lemma has_dx (x y : ℝ) : HasDerivAt (fun t => exampleFun t y) (y * factor x y) x := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · have hn := den_ne h
    have hdx := hasDerivAt_id x
    have H := (((hdx.mul_const y).mul ((hdx.pow 2).sub_const (y^2))).div
      ((hdx.pow 2).add_const (y^2)) hn)
    convert H using 1
    · rfl
    · dsimp [factor]; field_simp; ring
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [exampleFun, factor] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

private lemma antisymm (x y : ℝ) : exampleFun x y = - exampleFun y x := by
  unfold exampleFun; rw [add_comm (y^2) (x^2), ← neg_div]; ring

private lemma has_dy (x y : ℝ) : HasDerivAt (exampleFun x) (-(x * factor y x)) y := by
  convert (has_dx y x).neg using 1
  funext z; exact antisymm x z

private lemma abs_factor_le (x y : ℝ) : |factor x y| ≤ 2 := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · have hn := lt_of_le_of_ne (a := 0) (by positivity) (den_ne h).symm
    have h₁ : |(x^2-y^2)/(x^2+y^2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn, div_le_one hn]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg x],
        by nlinarith [sq_nonneg y]⟩
    have h₂ : |4*x^2*y^2/(x^2+y^2)^2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 4*x^2*y^2/(x^2+y^2)^2), div_le_one (sq_pos_of_pos hn)]
      nlinarith [sq_nonneg (x^2-y^2)]
    exact (abs_add_le ..).trans (by linarith)
  · push Not at h; obtain ⟨rfl, rfl⟩ := h; norm_num [factor]

private lemma cont_dx : Continuous (fun z : ℝ × ℝ => z.2 * factor z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · have hn := den_ne h
    unfold factor; fun_prop (disch := simp_all)
  · push Not at h; obtain ⟨rfl, rfl⟩ := h
    change Tendsto _ _ (𝓝 (0 * factor 0 0))
    rw [zero_mul, tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun z => abs_nonneg _) (g := fun z : ℝ × ℝ => |z.2| * 2)
    · rintro ⟨x,y⟩; exact (abs_mul y _).le.trans (mul_le_mul_of_nonneg_left (abs_factor_le x y)
        (abs_nonneg _))
    · simpa using ((continuous_snd.abs.mul_const (2 : ℝ)).continuousAt
        (x := ((0,0) : ℝ × ℝ))).tendsto

/-- **Continuous first partial derivatives of the example.**
For $F(x,y)=xy(x^2-y^2)/(x^2+y^2)$ with value zero at the origin, the two coordinate slice
derivatives exist at every point. Both $(x,y)\mapsto\partial_x F(x,y)$ and
$(x,y)\mapsto\partial_y F(x,y)$ are continuous on the whole plane.

Source: posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.6,
Exercise 8.6.2(a), p. 62. -/
theorem continuous_first_partials :
    (∀ x y, DifferentiableAt ℝ (fun t => exampleFun t y) x ∧
      DifferentiableAt ℝ (exampleFun x) y) ∧
    Continuous (fun z : ℝ × ℝ => deriv (fun t => exampleFun t z.2) z.1) ∧
    Continuous (fun z : ℝ × ℝ => deriv (exampleFun z.1) z.2) := by
  refine ⟨fun x y => ⟨(has_dx x y).differentiableAt, (has_dy x y).differentiableAt⟩, ?_, ?_⟩
  · simpa only [(has_dx _ _).deriv] using cont_dx
  · simp_rw [(has_dy _ _).deriv]
    exact (cont_dx.comp continuous_swap).neg

private lemma dx_axis (y : ℝ) : y * factor 0 y = -y := by
  by_cases h : y = 0
  · simp [h]
  · unfold factor; field_simp; ring

private noncomputable def mixed (x y : ℝ) := deriv (fun t => t * factor x t) y

private lemma mixed_zero : mixed 0 0 = -1 := by
  simp [mixed, dx_axis]

private lemma mixed_axis {x : ℝ} (hx : x ≠ 0) : mixed x 0 = 1 := by
  have H : DifferentiableAt ℝ (factor x) 0 := by
    unfold factor; fun_prop (disch := simp [hx])
  change deriv (fun t => t * factor x t) 0 = 1
  change deriv (id * factor x) 0 = 1
  rw [((hasDerivAt_id 0).mul H.hasDerivAt).deriv]; simp [factor, hx]

private lemma other_mixed (x y : ℝ) : deriv (fun t => deriv (exampleFun t) y) x = -mixed y x := by
  simp only [(has_dy _ _).deriv, mixed, deriv.fun_neg]

/-- **The two mixed partials have opposite values at the origin.**
For the planar function $F(x,y)=xy(x^2-y^2)/(x^2+y^2)$ extended by zero at the origin,
$\partial_y\partial_x F(0,0)=-1$ and $\partial_x\partial_y F(0,0)=1$. Both mixed slice
derivatives exist everywhere on the plane, including at the origin.

Source: posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.6,
Exercise 8.6.2(b), p. 62.
The exercise asks for inequality at the origin; the values $-1$ and $1$ are derived here. -/
theorem mixed_partial_values :
    (∀ x y, DifferentiableAt ℝ (fun t => deriv (fun u => exampleFun u t) x) y ∧
      DifferentiableAt ℝ (fun t => deriv (exampleFun t) y) x) ∧
    deriv (fun t => deriv (fun u => exampleFun u t) 0) 0 = -1 ∧
    deriv (fun t => deriv (exampleFun t) 0) 0 = 1 := by
  have h (x y : ℝ) : DifferentiableAt ℝ (fun t => t * factor x t) y := by
    by_cases H : x = 0
    · subst x; simp only [dx_axis]; fun_prop
    · have hn : x^2 + y^2 ≠ 0 := den_ne (Or.inl H)
      unfold factor; fun_prop (disch := simp_all)
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · simp_rw [(has_dx _ _).deriv, (has_dy _ _).deriv]; exact ⟨h x y, (h y x).neg⟩
  · simpa only [mixed, (has_dx _ _).deriv] using mixed_zero
  · rw [other_mixed, mixed_zero, neg_neg]

private lemma not_cont_mixed : ¬ContinuousAt (fun z : ℝ × ℝ => mixed z.1 z.2) (0,0) := by
  intro hc
  have H := hc.comp (f := fun t : ℝ => (t, (0 : ℝ))) (x := 0)
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt
  have H' : Tendsto (fun t : ℝ => mixed t 0) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa [Function.comp_def, mixed_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  have H₁ : Tendsto (fun t : ℝ => mixed t 0) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (mixed_axis ht).symm)
  linarith [tendsto_nhds_unique H' H₁]

/-- **Discontinuity of both mixed partial derivatives.**
For $F(x,y)=xy(x^2-y^2)/(x^2+y^2)$ extended by zero at the origin, neither the map
$(x,y)\mapsto\partial_y\partial_x F(x,y)$ nor the map $(x,y)\mapsto\partial_x\partial_y F(x,y)$
is continuous at the origin.

Source: posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.6,
Exercise 8.6.2(b), p. 62. -/
theorem not_continuousAt_mixed_partials :
    (¬ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => deriv (fun u => exampleFun u t) z.1) z.2)
      (0,0)) ∧
    (¬ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => deriv (exampleFun t) z.2) z.1) (0,0)) := by
  constructor
  · simpa only [mixed, (has_dx _ _).deriv] using not_cont_mixed
  · simp_rw [other_mixed]
    intro h
    apply not_cont_mixed
    simpa [Function.comp_def] using (h.comp (f := Prod.swap) (x := ((0,0) : ℝ × ℝ))
      continuous_swap.continuousAt).neg

end UnequalMixedPartials
