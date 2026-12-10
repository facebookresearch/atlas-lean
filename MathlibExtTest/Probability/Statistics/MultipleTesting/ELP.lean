/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.ELP
import Mathlib.Tactic.FinCases

/-!
# Tests for the e-value linear program

* **Two resolutions.** Two individual hypotheses, with the groups `{0}` and `{1}` of the finest
  resolution and the group `{0, 1}` of a coarser one, weights `1 / |A|` and level `1 / 2`. With
  e-values `(6, 0, 6)` the program rejects the finer group `{0}` rather than `{0, 1}`; with
  e-values `(2, 2, 6)` only the coarse group `{0, 1}` is self-consistent, and it is rejected.
* **One resolution.** For the groups `{0}` and `{1}` with e-values `(4, 1)` at level `1 / 2`,
  the program's solution, and so the e-BH rejection set, is `{0}`.
* **Relaxed e-values.** On a one-point space, the null statistics `2` and `0` have expectations
  summing to `2`, the number of hypotheses, although the first is not an e-value. At level `1`
  the program rejects the first, so the false discovery rate is `1`: the bound is attained.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.ELP

/-! ### Two resolutions -/

/-- The groups `{0}`, `{1}` and `{0, 1}` of two individual hypotheses. -/
def groups : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]

/-- The weights `1 / |A|` of the three groups. -/
noncomputable def weights : Fin 3 → ℝ := ![1, 1, 1 / 2]

-- With e-values `(6, 0, 6)`, the finer group `{0}` is rejected ...
example : ({0} : Finset (Fin 3)) ∈ eLPRejections groups weights ![6, 0, 6] (1 / 2) := by
  rw [(eLPRejections_nonempty_and_mem_iff groups weights
    (fun i => by fin_cases i <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2]
  refine ⟨⟨by norm_num [IsEBHSelfConsistent], by simp⟩, fun S => ?_⟩
  fin_cases S <;>
    norm_num [IsEBHSelfConsistent, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, groups,
      weights]

-- ... and the coarse group `{0, 1}` alone is not a solution.
example : ({2} : Finset (Fin 3)) ∉ eLPRejections groups weights ![6, 0, 6] (1 / 2) := by
  rw [(eLPRejections_nonempty_and_mem_iff groups weights
    (fun i => by fin_cases i <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2]
  rintro ⟨-, hmax⟩
  have := hmax {0} (by norm_num [IsEBHSelfConsistent]) (by simp)
  norm_num [weights] at this

-- With e-values `(2, 2, 6)`, only the coarse group `{0, 1}` can be rejected.
example : ({2} : Finset (Fin 3)) ∈ eLPRejections groups weights ![2, 2, 6] (1 / 2) := by
  rw [(eLPRejections_nonempty_and_mem_iff groups weights
    (fun i => by fin_cases i <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2]
  refine ⟨⟨by norm_num [IsEBHSelfConsistent], by simp⟩, fun S => ?_⟩
  fin_cases S <;>
    norm_num [IsEBHSelfConsistent, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, groups,
      weights]

/-! ### One resolution: the e-BH rejection set -/

/-- The groups `{0}` and `{1}` of a single resolution. -/
def singletons : Fin 2 → Finset (Fin 2) := ![{0}, {1}]

/-- Unit weights. -/
noncomputable def unitWeights : Fin 2 → ℝ := ![1, 1]

theorem singletons_pairwise_disjoint :
    Pairwise fun i j => Disjoint (singletons i) (singletons j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [singletons]

theorem mem_eLPRejections_singletons :
    ({0} : Finset (Fin 2)) ∈ eLPRejections singletons unitWeights ![4, 1] (1 / 2) := by
  rw [(eLPRejections_nonempty_and_mem_iff singletons unitWeights
    (fun i => by fin_cases i <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2]
  refine ⟨⟨by norm_num [IsEBHSelfConsistent], by simp⟩, fun S => ?_⟩
  fin_cases S <;>
    norm_num [IsEBHSelfConsistent, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, singletons,
      unitWeights]

-- The program's one solution is the e-BH rejection set, here `{0}`.
example : eBHRejections (1 / 2 : ℝ) ![4, 1] = {0} := by
  have h := eLPRejections_eq_singleton_eBHRejections singletons singletons_pairwise_disjoint
    (w := unitWeights) (e := ![4, 1]) (α := 1 / 2)
    (fun i => by fin_cases i <;> norm_num [unitWeights])
    (fun i => by fin_cases i <;> norm_num) (by norm_num)
  have hmem := mem_eLPRejections_singletons
  rw [h, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-! ### Relaxed e-values: the bound is attained -/

/-- Two null statistics on a one-point space, with values `2` and `0`. -/
noncomputable def relaxedStats : Fin 2 → Unit → ℝ := fun i _ => ![2, 0] i

-- The first statistic is not an e-value: its expectation is `2`.
example : ¬ IsEValue (Measure.dirac ()) (relaxedStats 0) := by
  intro h
  have := h.lintegral_le_one
  simp [relaxedStats] at this

theorem mem_eLPRejections_relaxed :
    ({0} : Finset (Fin 2)) ∈
      eLPRejections singletons unitWeights (fun j => relaxedStats j ()) 1 := by
  rw [(eLPRejections_nonempty_and_mem_iff singletons unitWeights
    (fun i => by fin_cases i <;> norm_num [relaxedStats]) (by norm_num : (0 : ℝ) ≤ 1)).2]
  refine ⟨⟨by norm_num [IsEBHSelfConsistent, relaxedStats], by simp⟩, fun S => ?_⟩
  fin_cases S <;>
    norm_num [IsEBHSelfConsistent, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, singletons,
      unitWeights, relaxedStats]

-- Both hypotheses are null and the statistics are relaxed e-values, so the program's false
-- discovery rate is at most `1`; it rejects `{0}`, a false discovery, so the bound is attained.
example : ∫ _ω, falseDiscoveryProportion Finset.univ ({0} : Finset (Fin 2)) ∂Measure.dirac () = 1 ∧
    ∫ _ω, falseDiscoveryProportion Finset.univ ({0} : Finset (Fin 2)) ∂Measure.dirac () ≤ 1 := by
  have h := integral_falseDiscoveryProportion_eLPRejections_le (μ := Measure.dirac ())
    (by norm_num : (0 : ℝ) ≤ 1) singletons unitWeights relaxedStats Finset.univ
    (fun i _ _ => by fin_cases i <;> norm_num [relaxedStats])
    (fun i _ => aemeasurable_const)
    (by simp [relaxedStats, Fin.sum_univ_two])
    (fun _ => {0}) (fun _ => mem_eLPRejections_relaxed) aemeasurable_const
  refine ⟨?_, h.2⟩
  simp [falseDiscoveryProportion]

end MathlibExtTest.Probability.Statistics.MultipleTesting.ELP
