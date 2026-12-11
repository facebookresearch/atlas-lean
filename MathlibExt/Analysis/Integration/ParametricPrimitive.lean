/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A primitive with a parameter and prescribed initial values

There are two different contributions to its differential: changing the parameter differentiates
the integrand and the initial function, whereas changing the endpoint evaluates the integrand.
No derivative in the integration variable is needed.
-/

@[expose] public section

open Function Filter Set MeasureTheory
open scoped Topology

namespace ParametricPrimitive

/-- **Primitive in one variable with parameter-dependent initial data.**
For real functions $g(x)$ and $h(x,t)$, set $P(x,y)=g(x)+\int_0^y h(x,t)\,dt$. The integral
is oriented, so a negative upper endpoint reverses the sign; the interval integral is assigned
zero for a nonintegrable section.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.9, p. 70. The book defines this primitive with differentiable initial data and a
continuous integrand with continuous first partial in $x$; the total interval-integral convention is
used here. -/
noncomputable def primitive (g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  g x + ∫ t in 0..y, h x t

variable {g : ℝ → ℝ} {h d : ℝ → ℝ → ℝ}

private theorem fixed_endpoint (hh : Continuous h.uncurry) (hd : Continuous d.uncurry)
    (hhx : ∀ x t, HasDerivAt (fun s => h s t) (d x t) x) (x y : ℝ) :
    HasDerivAt (fun z => ∫ t in 0..y, h z t) (∫ t in 0..y, d x t) x := by
  let S := Icc (x-1) (x+1)
  have hS : S ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := x-1) (b := x+1)).prod (isCompact_uIcc (a := 0) (b := y))
    |>.exists_bound_of_continuousOn hd.continuousOn
  have hc (z : ℝ) : Continuous (h z) := hh.comp (continuous_const.prodMk continuous_id)
  have dc (z : ℝ) : Continuous (d z) := hd.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (.of_forall (fun z => (hc z).aestronglyMeasurable)) ((hc x).intervalIntegrable _ _)
    (dc x).aestronglyMeasurable (bound := fun _ => B) _ intervalIntegrable_const
    (.of_forall (fun t _ z _ => hhx z t))).2
  exact .of_forall fun t ht z hz => hB (z,t) ⟨hz, uIoc_subset_uIcc ht⟩

private abbrev block (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).coprod (ContinuousLinearMap.toSpanSingleton ℝ b)

private theorem continuous_block {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => block (a z) (b z)) := by
  have hc (q : ℝ × ℝ → ℝ) (hq : Continuous q) :
      Continuous (fun z => ContinuousLinearMap.toSpanSingleton ℝ (q z)) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hq
  change Continuous (fun z => (ContinuousLinearMap.toSpanSingleton ℝ (a z)).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.toSpanSingleton ℝ (b z)).comp
    (ContinuousLinearMap.snd ℝ ℝ ℝ))
  exact ((hc a ha).clm_comp continuous_const).add ((hc b hb).clm_comp continuous_const)

/-- **Joint differential of the variable-endpoint primitive.**
Suppose $g:\mathbb R\to\mathbb R$ is continuously differentiable, $h(x,t)$ is continuous on the
plane, and $d(x,t)=\partial_x h(x,t)$ exists everywhere and is jointly continuous. The Fréchet
derivative of $P(x,y)=g(x)+\int_0^y h(x,t)\,dt$ at $(x,y)$ sends $(u,v)$ to
$u(g'(x)+\int_0^y d(x,t)\,dt)+v h(x,y)$. No derivative of $h$ in its second variable is assumed.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.9, p. 70, and Theorem 9.1.1, pp. 65–66. The explicit joint differential is
derived here. -/
theorem hasFDerivAt_primitive (hg : ContDiff ℝ 1 g) (hh : Continuous h.uncurry)
    (hd : Continuous d.uncurry) (hhx : ∀ x t, HasDerivAt (fun s => h s t) (d x t) x)
    (x y : ℝ) : HasFDerivAt (primitive g h).uncurry
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g x + ∫ t in 0..y, d x t)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (h x y))) (x,y) := by
  let a := fun x y => deriv g x + ∫ t in 0..y, d x t
  have ha : Continuous a.uncurry := (hg.continuous_deriv le_rfl |>.comp continuous_fst).add
    (intervalIntegral.continuous_parametric_primitive_of_continuous hd)
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod (f := primitive g h) (u := (x,y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (a x y))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (h x y))
  · exact .of_forall fun v => ((hg.differentiable one_ne_zero v.1).hasDerivAt.add
      (fixed_endpoint hh hd hhx v.1 v.2)).hasFDerivAt
  · refine .of_forall fun v => ?_
    have hc : Continuous (h v.1) := hh.comp (continuous_const.prodMk continuous_id)
    exact ((hc.integral_hasStrictDerivAt 0 v.2).hasDerivAt.const_add (g v.1)).hasFDerivAt
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuousAt.comp
      ha.continuousAt
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuousAt.comp
      hh.continuousAt

/-- **Regularity and initial condition for a parametric primitive.**
Let $g$ be $C^1$ on the real line and let $h$ be continuous on the real plane with a continuous
first partial derivative in its first coordinate everywhere. Then $P(x,y)=g(x)+\int_0^y h(x,t)\,dt$
is jointly $C^1$, has $P(x,0)=g(x)$, and satisfies $\partial_y P(x,y)=h(x,y)$ everywhere.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.9, p. 70. -/
theorem contDiff_primitive_and_initial_value (hg : ContDiff ℝ 1 g) (hh : Continuous h.uncurry)
    (hd : Continuous d.uncurry) (hhx : ∀ x t, HasDerivAt (fun s => h s t) (d x t) x) :
    ContDiff ℝ 1 (primitive g h).uncurry ∧ (∀ x, primitive g h x 0 = g x) ∧
      ∀ x y, HasDerivAt (primitive g h x) (h x y) y := by
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_block
    ((hg.continuous_deriv le_rfl |>.comp continuous_fst).add
      (intervalIntegral.continuous_parametric_primitive_of_continuous hd)) hh,
      fun z => hasFDerivAt_primitive hg hh hd hhx z.1 z.2⟩, by simp [primitive], ?_⟩
  intro x y
  exact (((hh.comp (continuous_const.prodMk continuous_id) : Continuous (h x)
    ).integral_hasStrictDerivAt 0 y).hasDerivAt.const_add (g x))

/-- **Uniqueness of the solution with prescribed initial values.**
Suppose $h(x,t)$ is continuous on the plane and $G(x,0)=g(x)$ for all real $x$. If for each $x$
the derivative of $t\mapsto G(x,t)$ exists at every $y$ and equals $h(x,y)$, then
$G(x,y)=g(x)+\int_0^y h(x,t)\,dt$ for all $x,y$. No differentiability in $x$ is required.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.1, Exercise 9.1.9, p. 70. Uniqueness among solutions only differentiable in the endpoint variable
is derived here. -/
theorem eq_primitive_of_initial_value (hh : Continuous h.uncurry) {G : ℝ → ℝ → ℝ}
    (h0 : ∀ x, G x 0 = g x) (hG : ∀ x y, HasDerivAt (G x) (h x y) y) : G = primitive g h := by
  funext x y
  have hc : Continuous (h x) := hh.comp (continuous_const.prodMk continuous_id)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y) (fun z _ => hG x z)
    (hc.intervalIntegrable _ _)
  simp only [primitive, H, h0]; ring

end ParametricPrimitive
