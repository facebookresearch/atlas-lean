/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopAllocation

public section

open Filter Topology Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory (binaryRelativeEntropy)
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopAllocationTests

-- A concrete separated two-arm instance.
private noncomputable def exampleInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨3/4, by constructor <;> norm_num⟩, ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

-- With two arms the information rate is the single pooled pair of the two arms.
example (w : PMF (Fin 2)) : exampleInstance.allocationRate w =
    w 0 * binaryRelativeEntropy (exampleInstance.prob 0) (exampleInstance.pooledMean w 1) +
      w 1 * binaryRelativeEntropy (exampleInstance.prob 1) (exampleInstance.pooledMean w 1) := by
  rw [BernoulliIdentificationInstance.allocationRate_eq_iInf_pooledMean]
  refine le_antisymm (iInf_le_of_le ⟨1, by decide⟩ le_rfl) (le_iInf fun ⟨a, ha⟩ => ?_)
  fin_cases a
  · exact absurd rfl ha
  · exact le_rfl

-- Both arms receive positive optimal proportions, and the time is positive and finite.
example (a : Fin 2) : 0 < exampleInstance.optimalAllocation a :=
  exampleInstance.optimalAllocation_pos a

example : 0 < exampleInstance.characteristicTime ∧ exampleInstance.characteristicTime ≠ ⊤ :=
  ⟨exampleInstance.characteristicTime_pos, exampleInstance.characteristicTime_ne_top⟩

-- The pooled pair of the second arm attains the max–min value at the optimum.
example : exampleInstance.optimalAllocation 0 *
      binaryRelativeEntropy (exampleInstance.prob 0)
        (exampleInstance.pooledMean exampleInstance.optimalAllocation 1) +
    exampleInstance.optimalAllocation 1 *
      binaryRelativeEntropy (exampleInstance.prob 1)
        (exampleInstance.pooledMean exampleInstance.optimalAllocation 1) =
    ⨆ w, exampleInstance.allocationRate w :=
  exampleInstance.pooled_optimalAllocation_eq_iSup (a := 1) (by decide)

-- Any maximizer of the information rate is the optimal allocation.
example {w : PMF (Fin 2)}
    (hw : exampleInstance.allocationRate w = ⨆ v, exampleInstance.allocationRate v) :
    w = exampleInstance.optimalAllocation :=
  exampleInstance.eq_optimalAllocation hw

-- The continuity statement applies along any filter, here to a constant sequence.
example (a : Fin 2) : Tendsto (fun _ : ℕ => exampleInstance.optimalAllocation a) atTop
    (𝓝 (exampleInstance.optimalAllocation a)) :=
  BernoulliIdentificationInstance.tendsto_optimalAllocation (μs := fun _ => exampleInstance)
    tendsto_const_nhds a

-- With one arm every proportion is optimal and the characteristic time vanishes.
theorem oneArm_eq_optimalAllocation (μ : BernoulliIdentificationInstance 1)
    (w : PMF (Fin 1)) : w = μ.optimalAllocation :=
  μ.eq_optimalAllocation (by
    have : IsEmpty {a : Fin 1 // a ≠ μ.best} := ⟨fun a => a.2 (Subsingleton.elim _ _)⟩
    have : Nonempty (PMF (Fin 1)) := ⟨w⟩
    simp only [μ.allocationRate_eq_iInf_pooledMean, iInf_of_empty, iSup_const])

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopAllocationTests
