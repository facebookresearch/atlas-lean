/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Global alignment scores of independent fair binary letters

The examples apply
`WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted.tendsto_globalScore_div`
to independent letters with equal probabilities of `0` and `1`, mismatch penalty `2`, and
deletion penalty `1`. They exercise expectation convergence and almost-sure convergence, and
check that the single-letter law gives both letters positive probability.

Sources: R. Arratia and M. S. Waterman, "A phase transition for the score in matching random
sequences allowing deletions", Annals of Applied Probability 4 (1994) 200–225,
doi:10.1214/aoap/1177005208, p.201 and equation (6) (p.204).
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace AlignmentScorePhaseTransitionTendstoGlobalScoreDiv

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
open WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted

open scoped ENNReal in
private noncomputable def letterLaw : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure letterLaw := by
  constructor
  norm_num [letterLaw]
  exact ENNReal.inv_two_add_inv_two

private noncomputable def binaryLaw : Measure (ℕ ⊕ ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ⊕ ℕ => letterLaw

private instance : IsProbabilityMeasure binaryLaw := by
  unfold binaryLaw
  infer_instance

private lemma binary_iid : IIDLetters binaryLaw (fun i ω => ω i) := by
  refine ⟨fun a => measurable_pi_apply _, ?_, ?_⟩
  · have h := iIndepFun_infinitePi (P := fun _ : ℕ ⊕ ℕ => letterLaw)
      (X := fun _ => id) (fun _ => measurable_id)
    exact h.precomp (Sum.map_injective.mpr ⟨Nat.succ_injective, Nat.succ_injective⟩)
  · intro a
    refine ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩
    simp only [binaryLaw, Measure.infinitePi_map_eval]

example : letterLaw {0} = 1 / 2 ∧ letterLaw {1} = 1 / 2 := by
  norm_num [letterLaw]

example : Tendsto
    (fun t : ℕ => (∫ ω, globalScore 2 1 (fun i ω => ω i) t ω ∂binaryLaw) / t)
    atTop (𝓝 (growthConst binaryLaw 2 1 (fun i ω => ω i))) :=
  (tendsto_globalScore_div binaryLaw (fun i ω => ω i) binary_iid 2 1
    (by norm_num) (by norm_num)).1

example : ∀ᵐ ω ∂binaryLaw, Tendsto
    (fun t : ℕ => globalScore 2 1 (fun i ω => ω i) t ω / t)
    atTop (𝓝 (growthConst binaryLaw 2 1 (fun i ω => ω i))) :=
  (tendsto_globalScore_div binaryLaw (fun i ω => ω i) binary_iid 2 1
    (by norm_num) (by norm_num)).2

end AlignmentScorePhaseTransitionTendstoGlobalScoreDiv
end DomainsTest.Biology.ComputationalBiology
