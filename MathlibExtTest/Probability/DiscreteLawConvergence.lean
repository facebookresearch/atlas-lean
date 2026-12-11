/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.DiscreteLawConvergence

open MeasureTheory Filter Topology
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.DiscreteLawConvergence

namespace MathlibExtTest.Probability.DiscreteLawConvergence

/-- Pointwise convergence of the masses gives total-variation convergence and the uniform
convergence of the distribution functions. -/
example (p : ℕ → PMF ℕ) (q : PMF ℕ)
    (hp : ∀ k, Tendsto (fun n => (p n k).toReal) atTop (𝓝 (q k).toReal)) :
    Tendsto (fun n => totalVariationDist (p n).toMeasure q.toMeasure) atTop (𝓝 0) ∧
      TendstoUniformly (fun n k => ∑ j ∈ Finset.range (k + 1), (p n j).toReal)
        (fun k => ∑ j ∈ Finset.range (k + 1), (q j).toReal) atTop := by
  obtain ⟨-, htfae, huniform⟩ := tendsto_cdf_mass_totalVariationDist_tfae p q
  have hd := (htfae.out 2 3).mp hp
  exact ⟨hd, (huniform hd).1⟩

/-- Pointwise convergence of the distribution functions gives pointwise convergence of the
masses. -/
example (p : ℕ → PMF ℕ) (q : PMF ℕ)
    (hF : ∀ k, Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), (p n j).toReal) atTop
      (𝓝 (∑ j ∈ Finset.range (k + 1), (q j).toReal))) (k : ℕ) :
    Tendsto (fun n => (p n k).toReal) atTop (𝓝 (q k).toReal) := by
  have h := ((tendsto_cdf_mass_totalVariationDist_tfae p q).2.1.out 1 2).mp hF
  exact h k

/-- For the point masses at `0` and `1`, the `ℓ¹` form gives the distance `1`, in agreement with
`totalVariationDist_dirac`. -/
example :
    1 / 2 * ∑' k, |((PMF.pure 0 : PMF ℕ) k).toReal - ((PMF.pure 1 : PMF ℕ) k).toReal| = 1 := by
  have h := (tendsto_cdf_mass_totalVariationDist_tfae (fun _ => PMF.pure 0) (PMF.pure 1)).1 0
  simp only [PMF.toMeasure_pure] at h
  rw [← h, totalVariationDist_dirac]
  norm_num

end MathlibExtTest.Probability.DiscreteLawConvergence
