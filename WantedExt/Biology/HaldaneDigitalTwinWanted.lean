/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.StatisticalGenetics.HaldaneDigitalTwin

/-!
# Haldane inheritance and digital twin randomization
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped BigOperators NNReal ProbabilityTheory

namespace WantedExt.Biology.HaldaneDigitalTwin

/-- **Transmission disequilibrium score.** The transmission disequilibrium statistic at one site. -/
noncomputable def transmissionScore (n c : ℕ) (p : Fin c → ℕ) (j : Sites c p)
    (x : Haplotypes n c p) (y : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ i, ((x i true j).toNat + (x i false j).toNat : ℕ) *
    (if y i = 1 then (1 : ℝ) else 0)

end WantedExt.Biology.HaldaneDigitalTwin
