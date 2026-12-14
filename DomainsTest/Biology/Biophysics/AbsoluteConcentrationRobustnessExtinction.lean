/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinction

/-!
# Disabled non-terminal reactions after extinction

`DomainsTest.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinction.exists_reachable_nonterminal_reactions_disabled`
derives a closed reachable class in which every reaction with a non-terminal source is disabled.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinction

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted
open WantedExt.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinctionWanted

private theorem exists_reachable_nonterminal_reactions_disabled {S ρ : Type*}
    (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ] (hcons : IsConservative N)
    (hδ : N.deficiency = 1)
    (heq : ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.massActionField k c = 0)
    {y₁ y₂ : S → ℕ} (hy₁ : IsNonTerminal N y₁) (hy₂ : IsNonTerminal N y₂)
    {i : S} (hdiff : DifferOnlyIn y₁ y₂ i) (x : S → ℕ) :
    ∃ x' : S → ℕ, Relation.ReflTransGen (Step N) x x' ∧
      ∀ x'' : S → ℕ, Relation.ReflTransGen (Step N) x' x'' →
        ∀ r : ρ, IsNonTerminal N (N.src r) → ¬ N.src r ≤ x'' := by
  obtain ⟨x', hx', hoff⟩ :=
    exists_reachable_forall_isTurnedOff N hcons hδ heq hy₁ hy₂ hdiff x
  refine ⟨x', hx', ?_⟩
  intro x'' hx'' r hr henabled
  obtain ⟨s, hs⟩ := hoff x'' hx'' (N.src r) hr
  exact (Nat.not_lt_of_ge (henabled s)) hs

end DomainsTest.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinction
