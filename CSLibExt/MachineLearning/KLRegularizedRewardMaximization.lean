/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedReward
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.Extr

/-!
# KL-regularized reward maximization

The KL-regularized reward objective `KLRegularizedReward.objective` in one statement: its
per-prompt form, the finite-sum form of the divergence, the extended-real bounds and the
absolute-continuity criterion, and the maximization problem over all policies. Each clause
follows from the results of `CSLibExt.MachineLearning.KLRegularizedReward` and
`InformationTheory.toReal_klDiv_toMeasure`.
-/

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
Preferences*, AISTATS 2024, PMLR 238, §2 and §3.1.2, equation (3). These sections define the
objective, not its extended-real bounds or absolute-continuity criterion
(`KLRegularizedReward.objective_lt_top`, `KLRegularizedReward.bot_lt_objective_iff`). -/
theorem klRegularizedReward {X Y : Type*} [Fintype X] [Fintype Y]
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
          KLRegularizedReward.objective ρ r πref β π) := by
  have hac : ∀ x, (π x).toMeasure ≪ (πref x).toMeasure ↔ ∀ y, πref x y = 0 → π x y = 0 := by
    intro x
    refine ⟨fun h y hy => ?_, InformationTheory.toMeasure_absolutelyContinuous⟩
    have h1 : (πref x).toMeasure {y} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
      exact hy
    have h2 := h h1
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at h2
  have hkl : ∀ x, klDiv (π x).toMeasure (πref x).toMeasure = ∞ ↔
      ∃ y, πref x y = 0 ∧ π x y ≠ 0 := by
    intro x
    constructor
    · intro h
      by_contra hc
      exact klDiv_ne_top (InformationTheory.toMeasure_absolutelyContinuous fun y hy =>
        not_not.mp fun hpy => hc ⟨y, hy, hpy⟩) Integrable.of_finite h
    · rintro ⟨y, hy, hpy⟩
      exact klDiv_of_not_ac fun h => hpy ((hac x).1 h y hy)
  refine ⟨rfl, ?_, ?_, hkl, KLRegularizedReward.objective_lt_top ρ r πref π hβ.le,
    KLRegularizedReward.bot_lt_objective_iff ρ r πref π hβ, ?_, isMaxOn_univ_iff⟩
  · intro x hx
    rw [← EReal.coe_ennreal_toReal (klDiv_ne_top
      (InformationTheory.toMeasure_absolutelyContinuous hx) Integrable.of_finite),
      InformationTheory.toReal_klDiv_toMeasure hx]
  · intro x y h
    simp [h]
  · rw [KLRegularizedReward.bot_lt_objective_iff ρ r πref π hβ]
    exact forall_congr' fun x => imp_congr_right fun _ => hac x

end Cslib.MachineLearning

end
