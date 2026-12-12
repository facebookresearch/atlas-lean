/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the allelic frequency spectrum of a splitting tree

The Yule tree: individuals never die (`PV = δ_∞`) and give birth at rate `b > 0`. The hypotheses
of the statements are satisfiable for it:

* the lifespan measure `Λ = b δ_∞` has the Laplace exponent `ψ(x) = x - b`, whose largest root is
  `α = b > 0`;
* `W(t) = e^{b t}` is the scale function of `Λ`;
* `PV {0} = 0`.
-/

open MeasureTheory Set
open scoped ENNReal
open Domains.Biology.PopulationGenetics.SplittingTree
open Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum

/-- The Laplace exponent of the Yule lifespan measure is `ψ(x) = x - b`. -/
theorem laplaceExponent_yule {b : ℝ} (hb : 0 < b) (x : ℝ) :
    laplaceExponent (ENNReal.ofReal b • Measure.dirac (⊤ : ℝ≥0∞)) x = x - b := by
  unfold laplaceExponent
  rw [integral_smul_measure, integral_dirac]
  simp [ENNReal.toReal_ofReal hb.le]

/-- The lifetime law `δ_∞` has no mass at `0`. -/
example : (Measure.dirac (⊤ : ℝ≥0∞)) {0} = 0 := by simp

/-- The largest root of `ψ` is `α = b`. -/
example {b : ℝ} (hb : 0 < b) :
    IsGreatest {x | laplaceExponent (ENNReal.ofReal b • Measure.dirac (⊤ : ℝ≥0∞)) x = 0} b := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp [laplaceExponent_yule hb]
  · have := hy
    simp only [mem_ofPred_eq, laplaceExponent_yule hb] at this
    linarith

/-- The Laplace transform of `e^{b r}` at `x > b` is `1 / (x - b)`. -/
theorem hasLaplace_exp {b x : ℝ} (hx : b < x) :
    HasLaplace (fun r : ℝ => ((Real.exp (b * r) : ℝ) : ℂ)) (x : ℂ) ((1 / (x - b) : ℝ) : ℂ) := by
  have h : (fun t : ℝ => Complex.exp (-(x : ℂ) * (t : ℂ)) • ((Real.exp (b * t) : ℝ) : ℂ)) =
      fun t : ℝ => Complex.exp (((b - x : ℝ) : ℂ) * (t : ℂ)) := by
    funext t
    rw [smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : (((b - x : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.ofReal_re]
    linarith
  refine ⟨?_, ?_⟩
  · unfold LaplaceConvergent
    rw [h]
    exact integrableOn_exp_mul_complex_Ioi hre 0
  · unfold laplace
    rw [h, integral_exp_mul_complex_Ioi hre 0]
    have hne : ((b - x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : b - x ≠ 0)
    have hne' : (x : ℂ) - b ≠ 0 := by
      exact_mod_cast (by linarith : x - b ≠ 0)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast at hne ⊢
    field_simp
    ring

/-- `W(t) = e^{b t}` is the scale function of the Yule lifespan measure. -/
example {b : ℝ} (hb : 0 < b) :
    IsScaleFunction (ENNReal.ofReal b • Measure.dirac (⊤ : ℝ≥0∞)) fun t => Real.exp (b * t) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun x hx hpos => ?_⟩
  have h := hpos x le_rfl
  rw [laplaceExponent_yule hb] at h
  rw [laplaceExponent_yule hb]
  exact hasLaplace_exp (by linarith)

end DomainsTest.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
