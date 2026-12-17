/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.MarkedDynkin
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Configuration, intensity and path-law checks for marked binary branching -/

open MathlibExt.Probability.MarkedBranching MeasureTheory ProbabilityTheory Multiset Set
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.MarkedBranching

private def still : (ℕ → ℝ) → ℕ → ℝ := fun _ _ => 0
private def pair : Config ℕ := (0, 7) ::ₘ (0, 7) ::ₘ 0

-- A nonlinear test cannot use the additive projection. At size two the squared size goes
-- from 4 to 9 (combined split rate 6), or to 1 (combined death rate 2).
example : generator still (fun _ => 3) (fun _ => 1) (fun η => (η.card : ℝ)^2) pair = 24 := by
  classical
  norm_num [generator, still, pair, sumAtoms]

-- Each of the two identical occurrences is lost to generation zero at rate 3+1.
example : generator still (fun _ => 3) (fun _ => 1) (sumAtoms (atGen 0 (fun _ => 1))) pair = -8 := by
  norm_num [generator_sumAtoms, pair, drift, atGen, still]

-- The four possible child contributions carry the original mark 7 in generation one.
example : generator still (fun _ => 3) (fun _ => 1) (sumAtoms (atGen 1 (fun x => (x : ℝ)))) pair = 84 := by
  norm_num [generator_sumAtoms, pair, drift, atGen, still]

-- Testing every particle gives 2(3-1), not 2(2·3-1).
example : generator still (fun _ => 3) (fun _ => 1) (sumAtoms (fun _ => 1)) pair = 4 := by
  norm_num [generator_sumAtoms, pair, drift, still]

-- With no particles there is neither immigration nor motion, even for a constant observable.
example (F : Config ℕ → ℝ) : generator still (fun _ => 3) (fun _ => 1) F 0 = 0 := by
  classical
  simp [generator]

-- One deterministic outcome with two equal marks: its intensity has mass two, although
-- the measure on outcomes is a probability. This uses the measure, not just its notation.
example : intensity (Measure.dirac ()) (fun _ => pair) 0 univ = 2 := by
  have h := lintegral_intensity (Measure.dirac ()) (fun _ => pair) 0 aemeasurable_const
    (show Measurable (fun _ : ℕ => (1 : ℝ≥0∞)) from measurable_const)
  calc
    _ = (1 : ℝ≥0∞) + 1 := by simpa [pair, atGen] using h
    _ = 2 := by norm_num

-- Random initial mark; only its own law is paired, with no generation-one mass.
example {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → E) (θ : E → ℝ) :
    moment P (fun ω => (0, Y ω) ::ₘ (0 : Config E)) (atGen 0 θ) = ∫ ω, θ (Y ω) ∂P := by
  simpa using moment_singleton P Y 0 θ

example {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → E) (θ : E → ℝ) :
    moment P (fun ω => (0, Y ω) ::ₘ (0 : Config E)) (atGen 1 θ) = 0 := by
  simpa using moment_singleton P Y 1 θ

-- Specialize the law-level balance, not a free density variable, to the Brownian gradient
-- operator. A random initial mark need only give the prescribed singleton almost surely.
example {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {X : ℝ → Ω → Config (Fin n → ℝ)} {Y : Ω → Fin n → ℝ}
    (hinit : X 0 =ᵐ[P] fun ω => (0,Y ω) ::ₘ 0) {τ : ℝ≥0} {Ψ : ℝ → (Fin n → ℝ) → ℝ}
    {b d : ℝ → (Fin n → ℝ) → ℝ≥0} {θ : (Fin n → ℝ) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : DynkinTest P ℱ X (fun s => gradientMotion τ (Ψ s)) b d T (sumAtoms (atGen 0 θ))) :
    moment P (X T) (atGen 0 θ) = (∫ ω, θ (Y ω) ∂P) + ∫ s in Ioc 0 T,
      moment P (X s) (atGen 0 (fun x => gradientMotion τ (Ψ s) θ x - ((b s x : ℝ) + d s x) * θ x)) := by
  rw [h.zero_balance hT (fun s => gradientMotion_const τ (Ψ s) 0)]
  apply congrArg (· + _)
  exact integral_congr_ae (hinit.mono fun ω hω => by simp [hω, atGen])

/-! ## An actual continuous-time law

Let the sample point be the lifetime, of positive exponential rate `r`. The single particle
keeps its mark until death, and the empty configuration is absorbing. Its signed tested mean
and its derivative can be computed without assuming any martingale or moment equation.
-/

private noncomputable def deathPath {E : Type*} (x : E) (t u : ℝ) : Config E :=
  if t < u then (0,x) ::ₘ 0 else 0

private theorem death_mean {E : Type*} (x : E) (f : ℕ × E → ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    moment (expMeasure r) (deathPath x t) f = Real.exp (-(r*t)) * f (0,x) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have e : (fun u => sumAtoms f (deathPath x t u)) = (Ioi t).indicator (fun _ => f (0,x)) := by
    funext u
    by_cases h : t < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
      simp [deathPath, h]
    · have hu : u ∉ Set.Ioi t := fun hu => h (Set.mem_Ioi.mp hu)
      rw [Set.indicator_of_notMem hu]
      simp [deathPath, h]
  rw [moment, e, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
    expMeasure_real_Ioi_of_nonneg hr ht]

-- The actual time derivative agrees with the expected configuration generator, not just
-- with the derivative of an unrelated scalar exponential. The domain includes t=0 on the right.
example {E : Type*} (x : E) (f : ℕ × E → ℝ) (r : ℝ≥0) (hr : 0 < (r : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => moment (expMeasure r) (deathPath x s) f)
      (∫ u, generator (fun _ _ => 0) (fun _ => 0) (fun _ => r) (sumAtoms f) (deathPath x t u)
        ∂expMeasure r) (Ici 0) t := by
  let g := drift (fun _ _ => 0) (fun _ => 0) (fun _ => r) f
  have he : (∫ u, generator (fun _ _ => 0) (fun _ => 0) (fun _ => r) (sumAtoms f) (deathPath x t u)
        ∂expMeasure r) = Real.exp (-((r : ℝ)*t)) * (-((r : ℝ) * f (0,x))) := by
    simp only [generator_sumAtoms]
    change moment (expMeasure r) (deathPath x t) g = _
    rw [death_mean x g hr ht]
    simp [g, drift]
  rw [he]
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-((r : ℝ)*s)) * f (0,x))
      (Real.exp (-((r : ℝ)*t)) * (-((r : ℝ) * f (0,x)))) t := by
    convert (((hasDerivAt_id t).const_mul (r : ℝ)).neg.exp.mul_const (f (0,x))) using 1 <;> simp
    ring
  exact hd.hasDerivWithinAt.congr (fun s hs => death_mean x f hr hs) (death_mean x f hr ht)

-- A single split clock, stopped at its first jump (not the unstopped binary process).
-- Both children survive this stopped observation. Their generation-one mass can exceed one.
example {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    moment (expMeasure r) (fun u => if t < u then (0,7) ::ₘ (0 : Config ℕ)
      else (1,7) ::ₘ (1,7) ::ₘ 0) (atGen 1 (fun _ => 1)) = 2 * (1 - Real.exp (-(r*t))) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have e : (fun u => sumAtoms (atGen 1 (fun _ => (1 : ℝ)))
      (if t < u then (0,7) ::ₘ (0 : Config ℕ) else (1,7) ::ₘ (1,7) ::ₘ 0)) =
      (Iic t).indicator (fun _ => (2 : ℝ)) := by
    funext u
    by_cases h : t < u
    · simp [h, atGen, Set.indicator, not_le.mpr h]
    · norm_num [h, atGen, Set.indicator, le_of_not_gt h]
  rw [moment, e, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, expMeasure_real_Ioi_of_nonneg hr ht]
  ring

end MathlibExtTest.Probability.MarkedBranching
