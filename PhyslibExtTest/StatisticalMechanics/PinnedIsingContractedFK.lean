/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.PinnedIsingContractedFK

/-!

# Tests for pinned Ising conditionals and the contracted FK law

-/

@[expose] public section

open WantedExt.StatisticalMechanics

namespace PhyslibExtTest.StatisticalMechanics.PinnedIsingContractedFK

/-!

## A. Gibbs weights and the terminal probability

-/

/-- The Ising Gibbs weights are positive. -/
example {V E : Type*} [Fintype V] [Fintype E] (edge : E → V × V)
    (loopless : ∀ e, (edge e).1 ≠ (edge e).2) (K : E → ℝ) (h : V → ℝ) (F I J : Finset V)
    (hIJ : Disjoint I J) (σ : StatMech.ConfigSpace V) :
    0 < (pinnedIsing_contractedFK edge loopless K h F I J hIJ).1.gibbsWeight σ := by
  rw [(pinnedIsing_contractedFK edge loopless K h F I J hIJ).2.1 σ]
  exact Real.exp_pos _

/-- The terminal probability is the FK probability of the connectivity event. -/
example {V E : Type*} [Fintype V] [Fintype E] (edge : E → V × V)
    (loopless : ∀ e, (edge e).1 ≠ (edge e).2) (K : E → ℝ) (h : V → ℝ) (F I J : Finset V)
    (hIJ : Disjoint I J) :
    (pinnedIsing_contractedFK edge loopless K h F I J hIJ).1.terminalProbability =
      (pinnedIsing_contractedFK edge loopless K h F I J hIJ).1.fkProbability
        {ω | terminalsConnected edge F I J ω} :=
  (pinnedIsing_contractedFK edge loopless K h F I J hIJ).2.2.2.2.2

end PhyslibExtTest.StatisticalMechanics.PinnedIsingContractedFK
