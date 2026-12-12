/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convexity from Jensen tests on the unit interval

A single cut of the unit interval gives a test function with any desired pair of values and
mixing weight. Both this function and its composite with an arbitrary real function have genuine
finite integrals: no regularity of the candidate convex function is needed for these tests.
-/

public section

open Set MeasureTheory
open scoped unitInterval

namespace Real

local notation "J" => (fun (t : I) (a b : ℝ) (u : I) ↦ ite (u ≤ t) a b)

private lemma cut_integrable (t : I) (a b : ℝ) : Integrable (J t a b) := by
  exact Integrable.piecewise (s := Iic t) measurableSet_Iic.nullMeasurableSet
    (integrable_const a).integrableOn (integrable_const b).integrableOn

/-- **Integrating a function of a two-valued interval test.**
On the unit interval with Lebesgue measure, fix a cut $t\in[0,1]$ and values $a,b\in\mathbb R$.
Put $g(u)=a$ for $u\le t$ and $g(u)=b$ otherwise. For any $F:\mathbb R\to\mathbb R$,
$F\circ g$ is integrable and its integral is $tF(a)+(1-t)F(b)$.

Source: The hint on p. 431 supplies the two-valued cut test for the problem posed as an exercise
in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §8.3, Exercise 8.9, p. 76,
https://bass.math.uconn.edu/. Integrability and the explicit formula for an arbitrary composite
are derived here. -/
theorem integral_comp_two_value_cut (F : ℝ → ℝ) (t : I) (a b : ℝ) :
    Integrable (fun u ↦ F (J t a b u)) ∧
      (∫ u, F (J t a b u)) = (t : ℝ) * F a + (1 - t) * F b := by
  have he : (fun u ↦ F (J t a b u)) = J t (F a) (F b) := by
    funext u
    by_cases h : u ≤ t <;> simp [h]
  rw [he]
  refine ⟨cut_integrable _ _ _, ?_⟩
  change (∫ u, (Iic t).piecewise (fun _ ↦ F a) (fun _ ↦ F b) u) = _
  rw [integral_piecewise measurableSet_Iic (integrable_const _).integrableOn
    (integrable_const _).integrableOn, compl_Iic, setIntegral_const, setIntegral_const]
  simp only [Measure.real, unitInterval.volume_Iic, unitInterval.volume_Ioi, smul_eq_mul,
    ENNReal.toReal_ofReal t.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2)]

/-- **Two-valued tests on the unit interval characterize convexity.**
A real function $F$ on $\mathbb R$ is convex precisely when
$F(\int g)\le\int F(g)$ for every function $g$ on the unit interval that has some constant
value $a$ on $[0,t]$ and another constant value $b$ on $(t,1]$, with $t\in[0,1]$. Both
integrals use Lebesgue measure.

Source: The converse is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §8.3, Exercise 8.9, p. 76, https://bass.math.uconn.edu/. The hint on p.
431 gives the single-cut test for that direction. The two-direction characterization for this test
family is derived here. -/
theorem convexOn_iff_jensen_two_value_cut (F : ℝ → ℝ) : ConvexOn ℝ univ F ↔
    ∀ (t : I) (a b : ℝ), F (∫ u, J t a b u) ≤ ∫ u, F (J t a b u) := by
  have hmean (t : I) (a b : ℝ) : (∫ u, J t a b u) = (t : ℝ) * a + (1 - t) * b :=
    (integral_comp_two_value_cut id t a b).2
  simp_rw [hmean, (integral_comp_two_value_cut F _ _ _).2]
  constructor
  · intro h t a b
    exact h.2 (mem_univ a) (mem_univ b) t.property.1 (sub_nonneg.mpr t.property.2) (by ring)
  · intro h
    refine ⟨convex_univ, fun a _ b _ w z hw hz hwz ↦ ?_⟩
    have h₁ : w ≤ 1 := by linarith
    have hz' : z = 1 - w := by linarith
    simpa only [smul_eq_mul, hz'] using h ⟨w, hw, h₁⟩ a b

/-- **A real function satisfying Jensen's inequality for bounded measurable tests is convex.**
Suppose $F:\mathbb R\to\mathbb R$ satisfies $F(\int g)\le\int F(g)$ for all bounded
measurable $g:[0,1]\to\mathbb R$, with Lebesgue measure on the unit interval. Then $F$ is
convex on $\mathbb R$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, §8.3, Exercise 8.9, p. 76, https://bass.math.uconn.edu/. The hint on p. 431 chooses two
values on the intervals separated by the desired mixing weight. -/
theorem convexOn_of_jensen_bounded_measurable (F : ℝ → ℝ)
    (h : ∀ g : I → ℝ, Measurable g → (∃ M : ℝ, ∀ u, |g u| ≤ M) →
      F (∫ u, g u) ≤ ∫ u, F (g u)) : ConvexOn ℝ univ F := by
  apply (convexOn_iff_jensen_two_value_cut F).mpr
  intro t a b
  apply h (J t a b) (Measurable.piecewise measurableSet_Iic measurable_const measurable_const)
  refine ⟨max |a| |b|, fun u ↦ ?_⟩
  by_cases hu : u ≤ t <;> simp [hu]

end Real
