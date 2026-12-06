/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
import Mathlib.Tactic.NormNum

/-! Tests for the two-state, two-sample instances: well-formedness on concrete instances
(accepted, and rejected for a zero denominator, a frequency above `1`, and samples of different
lengths), the frequency tensor of a well-formed instance with its exact entries, and its
normalization. -/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution

open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
open Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny

/-- Two characters; sample `0` has state-`1` frequencies `1/2, 1/3`, sample `1` has `2/3, 0`. -/
def i₀ : Instance := ([(1, 2), (1, 3)], [(2, 3), (0, 1)])

theorem wellFormed_i₀ : WellFormed i₀ := by
  unfold WellFormed i₀
  decide

/-- A zero denominator is malformed. -/
example : ¬ WellFormed ([(1, 0)], [(0, 1)]) := by
  unfold WellFormed
  decide

/-- A frequency `3/2 > 1` is malformed. -/
example : ¬ WellFormed ([(3, 2)], [(0, 1)]) := by
  unfold WellFormed
  decide

/-- Samples listing different numbers of characters are malformed. -/
example : ¬ WellFormed ([(1, 2)], [(1, 2), (1, 2)]) := by
  unfold WellFormed
  decide

/-- The tensor of `i₀`: `f_{0,(1,1)} = 1/3` and `f_{0,(1,0)} = 2/3`; `f_{1,(0,1)} = 2/3`. -/
example : tensor i₀ 0 ⟨1, by decide⟩ 1 = 1 / 3 ∧ tensor i₀ 0 ⟨1, by decide⟩ 0 = 2 / 3 ∧
    tensor i₀ 1 ⟨0, by decide⟩ 1 = 2 / 3 := by
  simp [tensor, stateOneFreq, i₀]
  norm_num

/-- The tensor of a well-formed instance is a frequency tensor. -/
example : IsFrequencyTensor (tensor i₀) := isFrequencyTensor_tensor wellFormed_i₀

end DomainsTest.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
