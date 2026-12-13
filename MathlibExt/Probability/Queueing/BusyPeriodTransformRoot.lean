/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! # The real root of the M/G/1 busy-period transform equation -/

public section

open MeasureTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

-- On the negative half-line the exponential has derivative at most one.
private lemma exp_diff_le {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) : |exp u - exp v| ≤ |u - v| := by
  rw [← one_mul |u - v|]
  exact (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx ↦ by rw [Real.norm_eq_abs, abs_of_pos (exp_pos x)]; exact exp_le_one_iff.mpr hx)
      hv hu

/-- **Unique real root of the busy-period transform equation.**
Let $B$ be a nonnegative service time on a probability space, with finite mean $m>0$, and
write $\widetilde B(u)=\mathbb E[e^{-u B}]$. If the arrival rate $\lambda>0$ satisfies
$\lambda m<1$, then for every real $s>0$ there is exactly one $x\in[0,1]$ with
$x=\widetilde B(s+\lambda-\lambda x)$.

Sources:
- J. Abate and W. Whitt, *Solving Probability Transform Functional Equations for Numerical
  Inversion*, [§1, (1.3)–(1.6) and the uniqueness statement after (1.6)](https://www.columbia.edu/~ww2040/solve.pdf#page=4).
  The source measures time in units of the mean service time; here the mean is $m$.
- I. Adan and J. Resing, *Queueing Systems* (2015),
  [§7.9, equation (7.20), p. 74](https://www.win.tue.nl/~iadan/queueing.pdf#page=74),
  for the busy-period equation in the original time units. -/
theorem existsUnique_busy_period_transform_root {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℝ}
    (hn : 0 ≤ᵐ[P] B) (hm : 0 < ∫ ω, B ω ∂P) {rate s : ℝ} (hr : 0 < rate)
    (hload : rate * (∫ ω, B ω ∂P) < 1) (hs : 0 < s) :
    ∃! x : ℝ, x ∈ Icc 0 1 ∧ x = mgf B P (-(s + rate - rate * x)) := by
  have hB : Integrable B P := by
    by_contra h
    exact hm.ne' (integral_undef h)
  let I := Icc (0 : ℝ) 1
  let a (x : ℝ) := -(s + rate - rate * x)
  let F (x : ℝ) (ω : Ω) := exp (a x * B ω)
  have ha {x} (hx : x ∈ I) : a x ≤ 0 := by
    dsimp [a]; linarith [mul_le_mul_of_nonneg_left hx.2 hr.le]
  have hFle {x} (hx : x ∈ I) : ∀ᵐ ω ∂P, F x ω ≤ 1 := by
    filter_upwards [hn] with ω hω
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (ha hx) hω)
  have hint {x} (hx : x ∈ I) : Integrable (F x) P :=
    (integrable_const (1 : ℝ)).mono' ((hB.aemeasurable.const_mul (a x)).exp.aestronglyMeasurable)
      (by simpa only [F, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hFle hx)
  let T (x : I) : I := ⟨∫ ω, F x ω ∂P, integral_nonneg (fun _ ↦ (exp_pos _).le), by
    simpa using integral_mono_ae (hint x.property) (integrable_const (1 : ℝ)) (hFle x.property)⟩
  let K : ℝ≥0 := ⟨rate * ∫ ω, B ω ∂P, (mul_pos hr hm).le⟩
  have hT : ContractingWith K T := by
    refine ⟨hload, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change |(∫ ω, F x ω ∂P) - ∫ ω, F y ω ∂P| ≤ (K : ℝ) * |(x : ℝ) - y|
    rw [← integral_sub (hint x.property) (hint y.property)]
    apply (abs_integral_le_integral_abs).trans
    calc (∫ ω, |F x ω - F y ω| ∂P) ≤ ∫ ω, (rate * |(x : ℝ) - y|) * B ω ∂P := by
           refine integral_mono_ae ((hint x.property).sub (hint y.property)).abs
             (hB.const_mul _) ?_
           filter_upwards [hn] with ω hb
           have he := exp_diff_le (mul_nonpos_of_nonpos_of_nonneg (ha x.property) hb)
             (mul_nonpos_of_nonpos_of_nonneg (ha y.property) hb)
           calc |F x ω - F y ω| ≤ |a x * B ω - a y * B ω| := he
             _ = _ := by
               rw [← sub_mul, abs_mul, abs_of_nonneg hb,
                 show a x - a y = rate * ((x : ℝ) - y) by dsimp [a]; ring,
                 abs_mul, abs_of_pos hr]
         _ = _ := by
           rw [integral_const_mul]
           change _ = (rate * ∫ ω, B ω ∂P) * |(x : ℝ) - y|
           ring
  have : Nonempty I := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let z := hT.fixedPoint T
  exact ⟨z, ⟨z.property, (congrArg Subtype.val hT.fixedPoint_isFixedPt).symm⟩,
    fun y hy ↦ congrArg Subtype.val (hT.fixedPoint_unique (x := ⟨y, hy.1⟩) (Subtype.ext hy.2.symm))⟩

end ProbabilityTheory
