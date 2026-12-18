/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoLevelSelection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the two-level selection model

Without selection, noise or group-level rates, all the processes are constant:

* the constant process at a point `c ∈ [0, 1]` is a Wright–Fisher diffusion with `s̄ = σ̄ = 0`;
* the constant measure is a solution of the limit equation with `s̄ = σ̄ = 0` and `r̄ = 0`;
* the constant configuration with one group of one individual is a particle process with
  `w_I = w_G = 0`, so that the hypotheses of the statements are satisfiable.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open Domains.Biology.PopulationGenetics.TwoLevelSelection

namespace DomainsTest.Biology.PopulationGenetics.TwoLevelSelection

/-- A constant process is a martingale for its own filtration. -/
theorem isMartingaleOf_const {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → S) (a : ℝ) :
    IsMartingaleOf P X fun _ _ => a :=
  ⟨fun _ => integrable_const a, fun _ _ _ _ _ => rfl⟩

/-- The product of Dirac masses at `0` is the Dirac mass at the zero configuration. -/
theorem pi_dirac_zero (m : ℕ) :
    Measure.pi (fun _ : Fin m => Measure.dirac (0 : ℕ)) = Measure.dirac fun _ => (0 : ℕ) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, (0 : ℕ) ∈ s i
  · have h' : (fun _ : Fin m => (0 : ℕ)) ∈ Set.pi univ s := fun i _ => h i
    rw [Set.indicator_of_mem h']
    simp [Measure.dirac_apply' _ (hs _), Set.indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h' : (fun _ : Fin m => (0 : ℕ)) ∉ Set.pi univ s := fun hm => hi (hm i (mem_univ i))
    rw [Set.indicator_of_notMem h']
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm

/-- The constant process at `c` is a Wright–Fisher diffusion without selection and noise. -/
example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ)
    (hc : c ∈ Icc (0 : ℝ) 1) : IsWFDiffusion 0 0 (Measure.dirac c) P fun _ _ => c where
  measurable _ := measurable_const
  continuous _ := continuous_const
  mem_Icc _ _ := hc
  law_zero := by simp [Measure.map_const]
  martingale f _ := by
    have e : (fun (t : ℝ≥0) (_ : Ω) => f c - timeIntegral (fun _ => wfGen 0 0 f c) t) =
        fun _ _ => f c := by
      funext t w
      simp [timeIntegral, wfGen]
    show IsMartingaleOf P _ (fun (t : ℝ≥0) (_ : Ω) =>
      f c - timeIntegral (fun _ => wfGen 0 0 f c) t)
    rw [e]
    exact isMartingaleOf_const P _ (f c)

/-- The constant measure is a solution of the limit equation without selection, noise and
group-level rate. -/
example (μ₀ : Measure ℝ) (h₀ : IsLawOn01 μ₀) :
    IsMeasureSolution 0 0 (fun _ => 0) μ₀ fun _ => μ₀ := by
  refine ⟨fun _ => h₀, rfl, fun f _ _ => continuous_const, fun f _ t => ?_⟩
  simp [wfGen]

/-- The generator of the Wright–Fisher diffusion on `f(x) = x²`. -/
example (s σ x : ℝ) :
    wfGen s σ (fun y => y ^ 2) x = -2 * s * x ^ 2 * (1 - x) + σ ^ 2 * x * (1 - x) := by
  have h1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
    funext y
    have : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact this.deriv
  have h2 : deriv (fun y : ℝ => 2 * y) x = 2 := by
    simp
  simp only [wfGen, h1, h2]
  ring

/-- The generator of the particle system at the configuration `(1, 2)` of two groups of two
individuals, with `w_I = w_G = s = 1`, `r(x) = x`, on the number of `C` in the first group:
`k = 1` gives `+1` at rate `1/2` and `-1` at rate `1`, and the replacement of the first group by
the second (`+1`) has rate `(1 + r(1))/2 = 1`, so the total is `1/2 - 1 + 1 = 1/2`. -/
example : particleGen 2 2 1 1 1 (fun x => x) (fun c => (c 0 : ℝ)) ![1, 2] = 1 / 2 := by
  simp [particleGen, Fin.sum_univ_two, Function.update_apply]
  norm_num

/-- The constant configuration of one group of one individual is a particle process without
individual-level and group-level rates. -/
example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ → ℝ) :
    IsParticleProcess 1 1 0 0 0 r (Measure.dirac 0) P fun _ _ => fun _ => 0 where
  measurable _ := measurable_const
  cadlag _ := IsCadlag.const
  law_zero := by
    simp [Measure.map_const, pi_dirac_zero]
  support := by simp
  martingale F _ := by
    have e : (fun (t : ℝ≥0) (_ : Ω) =>
        F (fun _ => 0) - timeIntegral (fun _ => particleGen 1 1 0 0 0 r F (fun _ => 0)) t) =
        fun _ _ => F (fun _ => 0) := by
      funext t w
      simp [timeIntegral, particleGen]
    show IsMartingaleOf P _ (fun (t : ℝ≥0) (_ : Ω) =>
      F (fun _ => 0) - timeIntegral (fun _ => particleGen 1 1 0 0 0 r F (fun _ => 0)) t)
    rw [e]
    exact isMartingaleOf_const P _ (F fun _ => 0)

end DomainsTest.Biology.PopulationGenetics.TwoLevelSelection
