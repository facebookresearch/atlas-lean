/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.IndivisibleWanted

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Fractional shares are nonnegative and allocate at most one unit of each good. -/
def IsFractionalAllocation {ι γ : Type*} [Fintype ι] (x : ι → γ → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1

/-- A fractional allocation is complete when every good is fully allocated. -/
def IsCompleteFractionalAllocation {ι γ : Type*} [Fintype ι]
    (x : ι → γ → ℝ) : Prop :=
  IsFractionalAllocation x ∧ ∀ g, ∑ i, x i g = 1

/-- An agent's additive utility from its fractional shares of the goods. -/
noncomputable def fractionalValue {ι γ : Type*} [Fintype γ]
    (v : ι → γ → ℝ) (x : ι → γ → ℝ) (i : ι) : ℝ :=
  ∑ g, v i g * x i g

/-- An integral allocation is fractionally Pareto optimal if no feasible fractional allocation
weakly improves every agent's utility and strictly improves at least one agent's utility. -/
def IsFractionallyParetoOptimal {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] (v : ι → γ → ℝ) (A : γ → ι) : Prop :=
  ¬ ∃ y : ι → γ → ℝ, IsFractionalAllocation y ∧
    (∀ i, value v A i ≤ fractionalValue v y i) ∧
    ∃ i, value v A i < fractionalValue v y i

/-- Every fractionally Pareto optimal integral allocation of finitely many goods among finitely
many agents with nonnegative additive valuations is Pareto optimal among integral allocations.
Integral allocations use the existing representation `A : γ → ι`, assigning each good to one
agent. Fractional competitors may leave part of a good unallocated; completeness means that
all per-good sums equal one, as in `IsCompleteFractionalAllocation`.

Source: S. Barman, S. K. Krishnamurthy and R. Vaish, *Finding Fair and Efficient Allocations*,
EC 2018, arXiv:1707.04731. -/
theorem_wanted isFractionallyParetoOptimal_to_isParetoOptimal
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) (hv : ∀ i g, 0 ≤ v i g)
    (h : IsFractionallyParetoOptimal v A) : IsParetoOptimal v A

end MathlibExt.GameTheory.FairDivision.IndivisibleWanted
