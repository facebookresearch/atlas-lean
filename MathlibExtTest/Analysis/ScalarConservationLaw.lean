/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ScalarConservationLaw

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp

/-!
# A traveling sine wave for the transport equation

`MathlibExtTest.Analysis.ScalarConservationLaw.traveling_sine_is_integral_weak_solution`
checks the classical-to-weak theorem on the nonconstant wave `sin (x₀ - t)`, with unit-speed
linear flux, nonzero initial data `sin x₀`, and the positive time horizon `1`.

## Main results

* `MathlibExtTest.Analysis.ScalarConservationLaw.traveling_sine_is_integral_weak_solution`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted

@[expose] public section

namespace MathlibExtTest.Analysis.ScalarConservationLaw

private theorem sine_memLp (c : ℝ) (μ : Measure (E 1 × ℝ)) :
    MemLp (fun p : E 1 × ℝ => Real.sin (p.1 0 - c * p.2)) ∞ μ := by
  apply memLp_top_of_bound (by fun_prop) 1
  filter_upwards [] with p
  simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _

private theorem traveling_sine_classical :
    IsClassicalC1Solution 1 (fun r => r • (EuclideanSpace.single 0 1 : E 1))
      (fun x => Real.sin (x 0)) (fun x t => Real.sin (x 0 - t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let coord : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
    have hcoord : ContDiff ℝ 1 (fun x : E 1 => x 0) := coord.contDiff
    have hfst : ContDiff ℝ 1 (Prod.fst : E 1 × ℝ → E 1) := contDiff_fst
    have hsnd : ContDiff ℝ 1 (Prod.snd : E 1 × ℝ → ℝ) := contDiff_snd
    exact ((hcoord.comp hfst).sub hsnd).sin.contDiffOn
  · intro x t ht
    let coord : E 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
    have hx := (coord.hasFDerivAt (x := x)).sub_const t |>.sin
    have htime := (Real.hasDerivAt_sin (x 0 - t)).comp t
      ((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t))
    have hx' : HasFDerivAt (fun y : E 1 => Real.sin (y 0 - t))
        (Real.cos (x 0 - t) • coord) x := by
      simpa [coord] using hx
    have htime' : HasDerivAt (fun s => Real.sin (x 0 - s))
        (-Real.cos (x 0 - t)) t := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using htime
    refine ⟨?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa [EuclideanSpace.single] using hx'.differentiableAt
    · rw [htime'.deriv]
      simp [coord, EuclideanSpace.single, partialDeriv, hx'.fderiv]
  · intro x
    simp
  · convert sine_memLp 1 (volume.prod (volume.restrict (Ioo 0 1))) using 1
    funext ⟨x, t⟩
    simp only [one_mul, Function.uncurry_apply_pair]

public theorem traveling_sine_is_integral_weak_solution :
    IsIntegralWeakSolution 1 (fun r => r • (EuclideanSpace.single 0 1 : E 1))
      (fun x => Real.sin (x 0)) (fun x t => Real.sin (x 0 - t)) := by
  have hF : ContDiff ℝ 1 (fun r : ℝ => r • (EuclideanSpace.single 0 1 : E 1)) :=
    contDiff_id.smul contDiff_const
  have hu₀ : MemLp (fun x : E 1 => Real.sin (x 0)) ∞ volume := by
    apply memLp_top_of_bound (by fun_prop) 1
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _
  exact classical_C1_solution_is_integral_weak_solution (by decide) (by norm_num)
    hF hu₀ traveling_sine_classical

end MathlibExtTest.Analysis.ScalarConservationLaw
