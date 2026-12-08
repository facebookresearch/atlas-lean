/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ReporterScalingInvariance
import Mathlib.Tactic.NormNum

/-!
# Tests for scaling invariance of the mRNA–protein reporter mean model

On the steady-state instance `τ = 2`, `M = 2`, `P = 6` with `α = 3` and
`δm = δp = 1`, which solves the reporter mean model, the rescaled pair with scales
`sM = 2` and `sP = 3` solves the system with transcription `2 * τ`, translation rate
`(3 / 2) * 3` and unchanged degradation rates. The rescaled mRNA and protein both have
derivative `0` at `t = 0`.

Sources: B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper,
J. R. E. Davis, M. R. H. White, A. J. Millar and D. A. Rand, "Reconstruction of
transcriptional dynamics from gene reporter data using differential equations",
Bioinformatics 24 (2008), no. 24, 2901–2907, Section 2, Eq. (1),
https://doi.org/10.1093/bioinformatics/btn562.
-/

namespace DomainsTest.Biology.ReporterScalingInvariance

open WantedExt.Biology.ReporterScalingInvarianceWanted

/-- Steady-state transcription `τ₀ = 2`. -/
private def tau0 : ℝ → ℝ := fun _ => 2

/-- Steady-state mRNA abundance `M₀ = 2`. -/
private def m0 : ℝ → ℝ := fun _ => 2

/-- Steady-state protein abundance `P₀ = 6`. -/
private def p0 : ℝ → ℝ := fun _ => 6

/-- The steady-state instance solves the reporter mean model with `α = 3` and
`δm = δp = 1`. -/
private theorem base_isSolution : IsReporterSolution tau0 m0 p0 3 1 1 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro t
    simp only [tau0]
    norm_num
  · intro t
    have hM0 : HasDerivAt m0 0 t := hasDerivAt_const t 2
    have hP0 : HasDerivAt p0 0 t := hasDerivAt_const t 6
    have eM0 : (0 : ℝ) = tau0 t - 1 * m0 t := by
      simp only [tau0, m0]
      norm_num
    have eP0 : (0 : ℝ) = 3 * m0 t - 1 * p0 t := by
      simp only [m0, p0]
      norm_num
    exact ⟨eM0 ▸ hM0, eP0 ▸ hP0⟩

/-- The rescaled steady-state pair solves the model with transcription `2 * τ₀`,
translation rate `(3 / 2) * 3` and unchanged degradation rates. -/
example : IsReporterSolution (fun t => (2 : ℝ) * tau0 t) (fun t => 2 * m0 t)
    (fun t => 3 * p0 t) (((3 : ℝ) / 2) * 3) 1 1 :=
  rescaled_isReporterSolution tau0 m0 p0 3 1 1 2 3 base_isSolution (by norm_num)
    (by norm_num)

/-- The rescaled translation rate is positive. -/
example : 0 < (((3 : ℝ) / 2) * 3) :=
  (rescaled_isReporterSolution tau0 m0 p0 3 1 1 2 3 base_isSolution (by norm_num)
    (by norm_num)).2.1

/-- The rescaled transcription stays non-negative. -/
example : ∀ t, 0 ≤ (2 : ℝ) * tau0 t :=
  (rescaled_isReporterSolution tau0 m0 p0 3 1 1 2 3 base_isSolution (by norm_num)
    (by norm_num)).1

/-- The rescaled mRNA has derivative `0` at `t = 0`. -/
example : HasDerivAt (fun t => (2 : ℝ) * m0 t) 0 0 := by
  have h := rescaled_isReporterSolution tau0 m0 p0 3 1 1 2 3 base_isSolution
    (by norm_num) (by norm_num)
  have hM := (h.2.2.2.2 0).1
  have eM : (fun t => (2 : ℝ) * tau0 t) 0 - 1 * ((fun t => (2 : ℝ) * m0 t) 0) = 0 := by
    simp only [tau0, m0]
    norm_num
  exact eM ▸ hM

/-- The rescaled protein has derivative `0` at `t = 0`. -/
example : HasDerivAt (fun t => (3 : ℝ) * p0 t) 0 0 := by
  have h := rescaled_isReporterSolution tau0 m0 p0 3 1 1 2 3 base_isSolution
    (by norm_num) (by norm_num)
  have hP := (h.2.2.2.2 0).2
  have eP : (((3 : ℝ) / 2) * 3) * ((fun t => (2 : ℝ) * m0 t) 0)
      - 1 * ((fun t => (3 : ℝ) * p0 t) 0) = 0 := by
    simp only [m0, p0]
    norm_num
  exact eP ▸ hP

end DomainsTest.Biology.ReporterScalingInvariance
