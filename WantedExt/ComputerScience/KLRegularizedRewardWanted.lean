/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.KLRegularizedReward
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.Extr

/-! # KL-regularized reward maximization -/

@[expose] public section

namespace Cslib.MachineLearning

open InformationTheory MeasureTheory
open scoped BigOperators ENNReal

/-- **KL-regularized reward maximization.** For finite prompts and responses, a prompt law `ρ`,
real reward `r`, reference policy `πref`, and `β > 0`, the KL-regularized reward objective
`KLRegularizedReward.objective` is the expected conditional reward minus `β` times conditional
KL, averaged over prompts. KL uses the natural logarithm, with zero policy mass contributing
zero, and is infinite exactly when the policy charges a response excluded by the reference.
The objective belongs to `[-∞, ∞)` and exceeds `-∞` exactly when support inclusion holds at
every prompt of positive `ρ` mass. Its maximization problem ranges over all policies
`X → PMF Y`.

Measurable singletons give the usual discrete measurable structure on the finite response
space; no full-support or global absolute-continuity assumption is imposed.

Sources: R. Rafailov et al., *Direct Preference Optimization: Your Language Model is Secretly a
Reward Model*, NeurIPS 2023, §3, equation (3), doi:10.52202/075280-2338;
M. Gheshlaghi Azar et al., *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024, PMLR 238, §2 and §3.1.2, equation (3). -/
theorem_wanted klRegularizedReward {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : PMF X) (r : X × Y → ℝ)
    (πref : X → PMF Y) (β : ℝ) (hβ : 0 < β) (π : X → PMF Y) :
    KLRegularizedReward.objective ρ r πref β π =
      ∑ x, ((ρ x).toReal : EReal) *
        (((∑ y, (π x y).toReal * r (x, y) : ℝ) : EReal) -
          (β : EReal) * (klDiv (π x).toMeasure (πref x).toMeasure : EReal)) ∧
    (∀ x, (∀ y, πref x y = 0 → π x y = 0) →
      (klDiv (π x).toMeasure (πref x).toMeasure : EReal) =
        ((∑ y, (π x y).toReal * Real.log ((π x y).toReal / (πref x y).toReal) : ℝ) :
          EReal)) ∧
    (∀ x y, π x y = 0 →
      (π x y).toReal * Real.log ((π x y).toReal / (πref x y).toReal) = 0) ∧
    (∀ x, klDiv (π x).toMeasure (πref x).toMeasure = ∞ ↔
      ∃ y, πref x y = 0 ∧ π x y ≠ 0) ∧
    KLRegularizedReward.objective ρ r πref β π < ⊤ ∧
    (⊥ < KLRegularizedReward.objective ρ r πref β π ↔
      ∀ x, 0 < ρ x → (π x).toMeasure ≪ (πref x).toMeasure) ∧
    (⊥ < KLRegularizedReward.objective ρ r πref β π ↔
      ∀ x, 0 < ρ x → ∀ y, πref x y = 0 → π x y = 0) ∧
    (IsMaxOn (KLRegularizedReward.objective ρ r πref β) Set.univ π ↔
      ∀ π' : X → PMF Y,
        KLRegularizedReward.objective ρ r πref β π' ≤
          KLRegularizedReward.objective ρ r πref β π)

end Cslib.MachineLearning

end
