/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BlahutArimotoContinuousOutputs

open MeasureTheory InformationTheory
open scoped ENNReal NNReal BigOperators Topology
namespace WantedExt.Biology.BlahutArimotoContinuousOutputsWanted

-- A zero mixture has a specified posterior even away from the support of the output law.
example {m d : ℕ} (p : Input m) (y : Response d) :
    posterior (fun _ _ => 0) p y = .single 0 := by
  simp [posterior, normalize]

-- A classifier giving the observed dose probability zero incurs infinite loss, not a zero score.
example {d : ℕ} (y : Response d) :
    empiricalLogScore (n := 1) (fun _ => y) (fun _ => (.single 0 : Input 1)) 1 = ⊥ := by
  simp [empiricalLogScore, Convexity.StdSimplex.weights_single]

-- An impossible prediction matters at positive mass but is ignored at zero mass.
example {d : ℕ} (f : Fin 2 → Response d → ℝ≥0) (hn : ∀ i, ∫⁻ y, (f i y : ℝ≥0∞) = 1) :
    let Q := fun _ : Response d => (.single 0 : Input 1)
    objective f (.single 0) Q = 0 ∧ objective f (.single 1) Q = ⊥ := by
  intro Q
  have pr (i : Fin 2) : IsProbabilityMeasure (responseLaw f i) :=
    ⟨by simp [responseLaw, withDensity_apply, hn]⟩
  simp [objective, logLoss, Q, Fin.sum_univ_two, Convexity.StdSimplex.weights_single,
    not_le.mpr (zero_lt_one : (0 : ℝ) < 1)]

-- When the two conditional response laws coincide, the optimum is not unique. The estimates
-- from any positive prior still converge to zero, without a differential entropy assumption.
example {d : ℕ} (g : Response d → ℝ≥0) (hg : Measurable g)
    (hn : ∫⁻ y, (g y : ℝ≥0∞) = 1) (p₀ : Input 1) (hp : ∀ i, 0 < p₀.weights i) :
    Filter.Tendsto (fun n => estimate (fun _ => g) (inputs (fun _ => g) p₀ n))
      Filter.atTop (𝓝 0) := by
  let f : Fin 2 → Response d → ℝ≥0 := fun _ => g
  let μ := volume.withDensity fun y => (g y : ℝ≥0∞)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, withDensity_apply, hn]⟩
  have hm (p : Input 1) : mixtureLaw f p = μ := by
    change (∑ i, ENNReal.ofReal (p.weights i) • μ) = μ
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i)]
    simp
  have hi (p : Input 1) : information f p = 0 := by
    simp only [information, hm]
    change ∑ i, ENNReal.ofReal (p.weights i) * klDiv μ μ = 0
    simp
  obtain ⟨c, hc, _, _, h⟩ :=
    (capacity_alternating_maximization f (fun _ => hg) (fun _ => hn)).2.2.1
  have hc' : c = 0 := by simpa [capacity, hi] using (congrArg EReal.toReal hc).symm
  simpa only [hc'] using (h p₀ hp).2.2.1

end WantedExt.Biology.BlahutArimotoContinuousOutputsWanted
