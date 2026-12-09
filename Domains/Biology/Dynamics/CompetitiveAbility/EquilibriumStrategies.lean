/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.CompetitiveAbility.Continuous
public import Domains.Biology.Dynamics.CompetitiveAbility.Discrete

/-!
# Equilibrium strategies of the competitive-ability games

Theorem 1 of Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson describes all
equilibrium strategies of the competition games between `n ≥ 2` species of microbes whose
strategies are distributions of competitive abilities with mean at most `1 / 2`
(`Domains.Biology.Dynamics.CompetitiveAbility.Discrete` and
`Domains.Biology.Dynamics.CompetitiveAbility.Continuous`). An equilibrium strategy is the
strategy of some species in some equilibrium point, a Nash equilibrium (Definition 3).

For `n ≥ 2` species: in the discrete model with abilities `x_j = j / M`, for `M` odd the
equilibrium strategies are the maps with the same positive value at every ability, and for even
`M ≠ 0` they are the strategies with mean competitive ability `1 / 2` that are constant on the
even indices and on the odd indices. In the continuous model they are the positive constant
functions. In both models (in the discrete one for every `M`), the sum of a nonempty finite
family of equilibrium strategies is an equilibrium strategy, and the equilibrium points are
exactly the profiles of equilibrium strategies.

The abilities `j / M` need `M ≠ 0`. With Lean's `x / 0 = 0`, the case `M = 0` has the single
ability `x_0 = 0`, and every strategy is then an equilibrium strategy
(`Discrete.isEquilibriumStrategy_of_eq_zero`), so the even case assumes `M ≠ 0`.

The proofs go through `MathlibExt.GameTheory.PopulationContest`: for `n ≥ 2` species, a profile
is an equilibrium point exactly when, for every species, no strategy beats the pooled strategy of
the other species and the species' own strategy breaks even against it; and the strategies that
no strategy beats are, in the discrete model with `M ≠ 0`, those of mean ability `1 / 2` with
`B(x_{j+2}) = B(x_j)` for every `j + 2 ≤ M` (with `M = 0`, every strategy), and, in the continuous
model, the constants.

## Main results

* `equilibriumStrategies_characterization`: Theorem 1 of the source, items 1-4.

## References

* S. Menden-Deuer, J. Rowlett, M. Nursultanov, S. Collins and T. Rynearson, "Biodiversity of
  marine microbes is safeguarded by phenotypic heterogeneity in ecological traits", PLoS ONE
  16(8) (2021) e0254799, Definitions 1-3, Eqs (1)-(4), Theorem 1 and its proofs in the S1 and
  S2 Appendices, <https://doi.org/10.1371/journal.pone.0254799>.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.CompetitiveAbility

open MathlibExt.GameTheory

/-- **Equilibrium strategies of the competitive-ability games.** In the games of `n ≥ 2`
species:
1. in the discrete model with abilities `x_j = j / M` and `M` odd, a map `B` on the abilities is
   an equilibrium strategy if and only if it has the same positive value at every ability;
2. in the discrete model with `M` even and `M ≠ 0`, `B` is an equilibrium strategy if and only
   if it is a strategy, `MCA(B) = 1 / 2`, `B(x_{2j}) = B(x_0)` for every `j` with `2j ≤ M`, and
   `B(x_{2j+1}) = B(x_1)` for every `j` with `2j + 1 ≤ M`;
3. in the continuous model, a continuous map `f` on `[0, 1]` is an equilibrium strategy if and
   only if it is a positive constant;
4. in the discrete model for every `M`, and in the continuous model, the sum of a nonempty
   finite family of equilibrium strategies is an equilibrium strategy, every profile of
   equilibrium strategies is an equilibrium point, and every equilibrium point consists of
   equilibrium strategies.

An equilibrium point is a Nash equilibrium of the game, and an equilibrium strategy is the
strategy of some species in some equilibrium point.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Theorem 1 (proofs in the S1 and S2 Appendices). -/
theorem equilibriumStrategies_characterization {n : ℕ} (hn : 2 ≤ n) :
    (∀ M : ℕ, Odd M → ∀ B : Fin (M + 1) → ℝ,
      Discrete.IsEquilibriumStrategy M n B ↔ ∃ c, 0 < c ∧ ∀ j, B j = c) ∧
    (∀ M : ℕ, Even M → M ≠ 0 → ∀ B : Fin (M + 1) → ℝ,
      Discrete.IsEquilibriumStrategy M n B ↔
        Discrete.IsStrategy B ∧ Discrete.mca B = 1 / 2 ∧
          (∀ (j : ℕ) (h : 2 * j < M + 1), B ⟨2 * j, h⟩ = B 0) ∧
          (∀ (j : ℕ) (h : 2 * j + 1 < M + 1), B ⟨2 * j + 1, h⟩ = B 1)) ∧
    (∀ f : C(unitInterval, ℝ),
      Continuous.IsEquilibriumStrategy n f ↔ ∃ c, 0 < c ∧ ∀ x, f x = c) ∧
    (∀ M : ℕ,
      (∀ {ι : Type} (s : Finset ι), s.Nonempty → ∀ B : ι → Fin (M + 1) → ℝ,
        (∀ i ∈ s, Discrete.IsEquilibriumStrategy M n (B i)) →
          Discrete.IsEquilibriumStrategy M n (∑ i ∈ s, B i)) ∧
      (∀ σ : Fin n → Discrete.strategies M,
        (∀ k, Discrete.IsEquilibriumStrategy M n (σ k)) → (Discrete.game M n).IsNash σ) ∧
      (∀ σ : Fin n → Discrete.strategies M,
        (Discrete.game M n).IsNash σ → ∀ k, Discrete.IsEquilibriumStrategy M n (σ k))) ∧
    ((∀ {ι : Type} (s : Finset ι), s.Nonempty → ∀ f : ι → C(unitInterval, ℝ),
        (∀ i ∈ s, Continuous.IsEquilibriumStrategy n (f i)) →
          Continuous.IsEquilibriumStrategy n (∑ i ∈ s, f i)) ∧
      (∀ σ : Fin n → Continuous.strategies,
        (∀ k, Continuous.IsEquilibriumStrategy n (σ k)) → (Continuous.game n).IsNash σ) ∧
      (∀ σ : Fin n → Continuous.strategies,
        (Continuous.game n).IsNash σ → ∀ k, Continuous.IsEquilibriumStrategy n (σ k))) := by
  refine ⟨fun M hM B ↦ ?_, fun M _ hM0 B ↦ ?_, fun f ↦ ?_, fun M ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (Discrete.isEquilibriumStrategy_iff_balanced hn B).trans
      (Discrete.isStrategy_and_mem_balanced_iff_of_odd hM B)
  · exact (Discrete.isEquilibriumStrategy_iff_balanced hn B).trans
      (Discrete.isStrategy_and_mem_balanced_iff_even_odd hM0 B)
  · exact (Continuous.isEquilibriumStrategy_iff_constants hn f).trans
      (Continuous.isStrategy_and_mem_constants_iff f)
  · intro ι s hs B hB
    simp only [Discrete.isEquilibriumStrategy_iff_contest] at hB ⊢
    exact PopulationContest.IsEquilibriumStrategy.sum Discrete.strategies_add_mem
      Discrete.abundanceₗ_pos Discrete.advₗ_isAlt (Discrete.balanced M)
      Discrete.isUnbeatable_iff hn hs hB
  · intro σ hσ
    exact (Discrete.isNash_iff_balanced hn σ).mpr fun k ↦
      ((Discrete.isEquilibriumStrategy_iff_balanced hn _).mp (hσ k)).2
  · intro σ hσ k
    exact ⟨σ, hσ, k, rfl⟩
  · intro ι s hs f hf
    simp only [Continuous.isEquilibriumStrategy_iff_contest] at hf ⊢
    exact PopulationContest.IsEquilibriumStrategy.sum Continuous.strategies_add_mem
      Continuous.abundanceₗ_pos Continuous.advₗ_isAlt Continuous.constants
      Continuous.isUnbeatable_iff hn hs hf
  · intro σ hσ
    exact (Continuous.isNash_iff_constants hn σ).mpr fun k ↦
      ((Continuous.isEquilibriumStrategy_iff_constants hn _).mp (hσ k)).2
  · intro σ hσ k
    exact ⟨σ, hσ, k, rfl⟩

end Domains.Biology.Dynamics.CompetitiveAbility
