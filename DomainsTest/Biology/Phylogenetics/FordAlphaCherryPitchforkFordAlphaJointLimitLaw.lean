/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaJointLimitLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Joint limit law of cherries and pitchforks under Ford's alpha model: tests

Both conjuncts of `ford_alpha_joint_limit_law` on a concrete noise: the coordinates of the
infinite product of Lebesgue measure on `[0, 1]`. The strong law is checked with the limits
evaluated for the Yule model (`α = 0`), and through the cherry density `Cₙ / n → 2 / 7` at
`α = 1 / 3`. The central limit theorem is checked with the covariance matrix evaluated for the
Yule model (`α = 0`) and the uniform model (`α = 1 / 2`), where the limiting cross-covariance
vanishes.
-/

namespace DomainsTest.Biology.FordAlphaCherryPitchforkFordAlphaJointLimitLaw

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Phylogenetics.FordAlphaModel
open WantedExt.Biology.FordAlphaCherryPitchforkWanted

/-- The infinite product of Lebesgue measure on `[0, 1]`. -/
private noncomputable abbrev P0 : Measure (ℕ → unitInterval) :=
  Measure.infinitePi (fun _ => volume)

/-- The coordinate noise: an i.i.d. uniform sequence. -/
private def U0 : ℕ → (ℕ → unitInterval) → unitInterval := fun n ω => ω n

private theorem U0_indep : iIndepFun U0 P0 :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

private theorem U0_law (n : ℕ) : HasLaw (U0 n) volume P0 :=
  ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩

/-- Yule model: `(Aₙ, Cₙ) / n → (1 / 6, 1 / 3)` almost surely. -/
example : ∀ᵐ ω ∂P0, Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ • jointCounts 0 U0 n ω) atTop
    (𝓝 (pairVec (1 / 6) (1 / 3))) := by
  have h := (ford_alpha_joint_limit_law P0 U0 U0_indep U0_law 0 (by norm_num)).1
  have e : fordMean 0 = pairVec (1 / 6) (1 / 3) := by
    simp only [fordMean, fordNu, fordMu]
    norm_num
  rwa [e] at h

/-- At `α = 1 / 3`, the cherry density `Cₙ / n` tends to `2 / 7` almost surely. -/
example : ∀ᵐ ω ∂P0, Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * cherryCount (fordTree (1 / 3) U0 n ω))
    atTop (𝓝 (2 / 7)) := by
  have h := (ford_alpha_joint_limit_law P0 U0 U0_indep U0_law (1 / 3) (by norm_num)).1
  filter_upwards [h] with ω hω
  have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).tendsto _).comp hω
  have hv : (fordMean (1 / 3 : ℝ)) 1 = 2 / 7 := by
    simp only [fordMean, pairVec, fordMu]
    norm_num
  rw [hv] at h1
  refine h1.congr fun n => ?_
  simp [jointCounts, pairVec]

/-- Yule model: the central limit theorem with the covariance matrix evaluated. -/
example : TendstoInDistribution
    (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ • (jointCounts 0 U0 n ω - ((n : ℝ) • fordMean 0)))
    atTop id (fun _ => P0)
    (multivariateGaussian 0 !![23 / 420, -1 / 45; -1 / 45, 2 / 45]) := by
  have h := (ford_alpha_joint_limit_law P0 U0 U0_indep U0_law 0 (by norm_num)).2
  have e : fordCov 0 = !![23 / 420, -1 / 45; -1 / 45, 2 / 45] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fordCov, fordTauSq, fordRho, fordSigSq] <;> norm_num
  rwa [e] at h

/-- Uniform model: the central limit theorem with uncorrelated limiting coordinates. -/
example : TendstoInDistribution
    (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
      (jointCounts (1 / 2) U0 n ω - ((n : ℝ) • fordMean (1 / 2))))
    atTop id (fun _ => P0) (multivariateGaussian 0 !![3 / 64, 0; 0, 1 / 16]) := by
  have h := (ford_alpha_joint_limit_law P0 U0 U0_indep U0_law (1 / 2) (by norm_num)).2
  have e : fordCov (1 / 2) = !![3 / 64, 0; 0, 1 / 16] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fordCov, fordTauSq, fordRho, fordSigSq] <;> norm_num
  rwa [e] at h

end DomainsTest.Biology.FordAlphaCherryPitchforkFordAlphaJointLimitLaw
