/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Valuation.DiscreteValuationCompletion

@[expose] public section

/-- The completion of a discretely valued field is complete, and its valuation is discrete. -/
example {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [v.IsRankOneDiscrete] (π : v.valuationSubring) (hπ : v.IsUniformizer (π : K)) :
    CompleteSpace v.Completion ∧
      (Valued.extensionValuation (K := WithVal v) :
        Valuation v.Completion Γ₀).IsRankOneDiscrete :=
  ⟨(Valuation.discreteValuation_completion v π hπ).2.1,
    (Valuation.discreteValuation_completion v π hπ).2.2.1⟩
