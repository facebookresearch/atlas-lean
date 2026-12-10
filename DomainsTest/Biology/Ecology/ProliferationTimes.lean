/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ProliferationTimes
import Mathlib.Tactic.NormNum

/-!
# Tests for the times of Bernoulli proliferation at the critical parameter

* The limits of the time ratios for small graphs: `3` on `K₃`, `12/5` on the cycle `C₄` and `15/7`
  on the star `S₃`, for any critical parameter `p_c(r)`.
* The cycle with three vertices is `K₃`, and the two formulas agree there.
-/

namespace DomainsTest.Biology.Ecology.ProliferationTimes

open Finset Filter Topology Domains.Biology.Ecology.ProliferationProcess
open Domains.Biology.Ecology.ProliferationTimes

-- On `K₃` the limit is `(N - 1) H_{N - 1} = 3`.
example {pc : ℝ → ℝ} (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
    meanFixationProb (bernoulliMatrix (⊤ : SimpleGraph (Fin 3)) r (pc r)) =
      Domains.Biology.Ecology.BirthDeathMoran.fixationProb (⊤ : SimpleGraph (Fin 3)) (fun _ => r)
        (fun _ => 1)) :
    Tendsto (fun r => meanAbsorptionTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (⊤ : SimpleGraph (Fin 3))
          (fun _ => r) (fun _ => 1)) /
        meanAbsorptionTime (bernoulliMatrix (⊤ : SimpleGraph (Fin 3)) r (pc r))) atTop (𝓝 3) := by
  have h := (tendsto_ratio_complete (V := Fin 3) (by simp) hpc).1
  have hval : ((Fintype.card (Fin 3) : ℝ) - 1) * (harmonic (Fintype.card (Fin 3) - 1) : ℝ) = 3 := by
    norm_num [harmonic, Finset.sum_range_succ]
  rwa [hval] at h

-- On `C₄` the limit is `2 N (N - 1) / ((N + 1) (N - 2)) = 12/5`.
example {pc : ℝ → ℝ} (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
    meanFixationProb (bernoulliMatrix (SimpleGraph.cycleGraph 4) r (pc r)) =
      Domains.Biology.Ecology.BirthDeathMoran.fixationProb (SimpleGraph.cycleGraph 4)
        (fun _ => r) (fun _ => 1)) :
    Tendsto (fun r => meanFixationTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix (SimpleGraph.cycleGraph 4)
          (fun _ => r) (fun _ => 1)) /
        meanFixationTime (bernoulliMatrix (SimpleGraph.cycleGraph 4) r (pc r))) atTop
      (𝓝 (12 / 5)) := by
  have h := (tendsto_ratio_cycle (by norm_num) hpc).2
  norm_num at h
  exact h

-- On the star `S₃` the limit is `N / (3 N - 2) · (N - 1) (H₁ + H₂) = 15/7`.
example {pc : ℝ → ℝ} (hpc : ∀ᶠ r in atTop, pc r ∈ Set.Ioc (0 : ℝ) 1 ∧
    meanFixationProb (bernoulliMatrix (SimpleGraph.starGraph (0 : Fin 3)) r (pc r)) =
      Domains.Biology.Ecology.BirthDeathMoran.fixationProb (SimpleGraph.starGraph (0 : Fin 3))
        (fun _ => r) (fun _ => 1)) :
    Tendsto (fun r => meanAbsorptionTime
        (Domains.Biology.Ecology.BirthDeathMoran.transitionMatrix
          (SimpleGraph.starGraph (0 : Fin 3)) (fun _ => r) (fun _ => 1)) /
        meanAbsorptionTime (bernoulliMatrix (SimpleGraph.starGraph (0 : Fin 3)) r (pc r))) atTop
      (𝓝 (15 / 7)) := by
  have h := (tendsto_ratio_star (V := Fin 3) (by simp) hpc).1
  have hval : (Fintype.card (Fin 3) : ℝ) / (3 * Fintype.card (Fin 3) - 2) *
      (((Fintype.card (Fin 3) : ℝ) - 1) *
        ∑ i ∈ range (Fintype.card (Fin 3) - 1), (harmonic (i + 1) : ℝ)) = 15 / 7 := by
    norm_num [harmonic, Finset.sum_range_succ]
  rwa [hval] at h

-- The cycle formula at `N = 3` is the complete-graph formula at `N = 3`.
example : 2 * (3 : ℝ) * (3 - 1) / ((3 + 1) * (3 - 2)) = ((3 : ℝ) - 1) * (harmonic 2 : ℝ) := by
  norm_num [harmonic, Finset.sum_range_succ]

end DomainsTest.Biology.Ecology.ProliferationTimes
