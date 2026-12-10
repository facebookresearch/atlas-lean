/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SubgamePerfectUniqueness
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Uniqueness of the subgame-perfect equilibrium without continuation ties

* With a tie, uniqueness fails: when both actions of player `0` give her `0`, both choices are
  subgame perfect, and the hypothesis of statement 2 fails.
* One decision node of player `0` with two leaves at which every player's payoffs differ: the
  hypothesis of statement 3 holds, so the subgame-perfect equilibrium is unique.
* With a chance node, distinct payoffs at the leaves do not exclude ties: player `0` chooses
  between a fair coin over the payoffs `0` and `2` and a sure `1`; every player's payoffs at the
  three leaves differ, yet both choices are subgame perfect.
-/

open MathlibExt.GameTheory PerfectInfoChanceGame

namespace MathlibExtTest.GameTheory.SubgamePerfectUniqueness

/-! ### A tie -/

private def tieGame : PerfectInfoChanceGame (Fin 2) := .node 0 fun _ : Fin 2 => .leaf fun _ => 0

-- Player `0` chooses `a`.
private def tieProfile (a : Fin 2) : ∀ i, Strategy tieGame i := fun _ => (fun _ => a, fun _ => ())

private theorem tieProfile_isBackwardInduction (a : Fin 2) :
    IsBackwardInduction tieGame (tieProfile a) :=
  ⟨fun _ => le_rfl, fun _ => trivial⟩

-- Both choices are subgame perfect, so the subgame-perfect equilibrium is not unique.
example : ¬ ∃! σ, IsSubgamePerfect tieGame σ := by
  rintro ⟨σ, -, hσ⟩
  have h := congrArg (fun τ : ∀ i, Strategy tieGame i => (τ 0).1 rfl)
    ((hσ _ (tieProfile_isBackwardInduction 0).isSubgamePerfect).trans
      (hσ _ (tieProfile_isBackwardInduction 1).isSubgamePerfect).symm)
  change (0 : Fin 2) = 1 at h
  exact absurd h (by decide)

-- The hypothesis of statement 2 fails.
example : ¬ ∀ σ, IsBackwardInduction tieGame σ → IsStrictBackwardInduction tieGame σ := by
  intro h
  have hlt := (h _ (tieProfile_isBackwardInduction 0)).1 1 (by change (1 : Fin 2) ≠ 0; decide)
  change (0 : ℝ) < 0 at hlt
  exact lt_irrefl _ hlt

/-! ### Distinct payoffs at the leaves -/

private def distinctChild : Fin 2 → PerfectInfoChanceGame (Fin 2)
  | 0 => .leaf ![1, 0]
  | 1 => .leaf ![0, 1]

private def distinctGame : PerfectInfoChanceGame (Fin 2) := .node 0 distinctChild

private theorem distinctGame_hasNoChanceNodes : HasNoChanceNodes distinctGame := by
  intro k
  fin_cases k <;> trivial

private theorem distinctGame_payoffs (u v : Node distinctGame) (huv : u ≠ v) (p q : Fin 2 → ℝ)
    (hu : u.subtree = .leaf p) (hv : v.subtree = .leaf q) (j : Fin 2) : p j ≠ q j := by
  cases u with
  | root => cases hu
  | underChoice k u =>
    cases v with
    | root => cases hv
    | underChoice k' v =>
      fin_cases k <;> fin_cases k' <;> cases u <;> cases v <;> cases hu <;> cases hv <;>
        first
        | exact absurd rfl huv
        | (fin_cases j <;> simp)

-- The subgame-perfect equilibrium is unique.
example : ∃ σ, IsBackwardInduction distinctGame σ ∧
    ∀ τ, IsSubgamePerfect distinctGame τ ↔ τ = σ :=
  (existsUnique_isSubgamePerfect_of_noContinuationTies distinctGame).2.1
    ((existsUnique_isSubgamePerfect_of_noContinuationTies distinctGame).2.2
      distinctGame_hasNoChanceNodes distinctGame_payoffs)

/-! ### A chance node -/

private noncomputable def fairCoin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private def coinChild : Fin 2 → PerfectInfoChanceGame (Fin 2)
  | 0 => .leaf ![0, 0]
  | 1 => .leaf ![2, 1]

private noncomputable def chanceChild : Fin 2 → PerfectInfoChanceGame (Fin 2)
  | 0 => .chance fairCoin coinChild
  | 1 => .leaf ![1, 2]

private noncomputable def chanceGame : PerfectInfoChanceGame (Fin 2) := .node 0 chanceChild

-- Player `0` chooses `a`.
private def chanceProfile (a : Fin 2) : ∀ i, Strategy chanceGame i := fun _ =>
  (fun _ => a, fun k => match k with
    | 0 => fun k' => match k' with
      | 0 => ()
      | 1 => ()
    | 1 => ())

private theorem coin_outcome (τ : ∀ i, Strategy (chanceChild 0) i) :
    (chanceChild 0).outcome τ 0 = 1 := by
  change ∑ k, (fairCoin k).toReal * (coinChild k).outcome (fun i => τ i k) 0 = 1
  rw [Fin.sum_univ_two]
  change (fairCoin 0).toReal * 0 + (fairCoin 1).toReal * 2 = 1
  simp only [fairCoin, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem chanceChild_outcome (k : Fin 2) (τ : ∀ i, Strategy (chanceChild k) i) :
    (chanceChild k).outcome τ 0 = 1 := by
  fin_cases k
  · exact coin_outcome τ
  · rfl

private theorem chanceProfile_isBackwardInduction (a : Fin 2) :
    IsBackwardInduction chanceGame (chanceProfile a) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [chanceChild_outcome]
    exact (chanceChild_outcome a _).ge
  · fin_cases k
    · intro m
      fin_cases m <;> trivial
    · trivial

private theorem chanceGame_payoffs (u v : Node chanceGame) (huv : u ≠ v) (p q : Fin 2 → ℝ)
    (hu : u.subtree = .leaf p) (hv : v.subtree = .leaf q) (j : Fin 2) : p j ≠ q j := by
  cases u with
  | root => cases hu
  | underChoice k u =>
    cases v with
    | root => cases hv
    | underChoice k' v =>
      fin_cases k <;> fin_cases k'
      · cases u with
        | root => cases hu
        | underChance m u =>
          cases v with
          | root => cases hv
          | underChance m' v =>
            fin_cases m <;> fin_cases m' <;> cases u <;> cases v <;> cases hu <;> cases hv <;>
              first
              | exact absurd rfl huv
              | (fin_cases j <;> simp)
      · cases u with
        | root => cases hu
        | underChance m u =>
          fin_cases m <;> cases u <;> cases v <;> cases hu <;> cases hv <;> fin_cases j <;> simp
      · cases v with
        | root => cases hv
        | underChance m v =>
          fin_cases m <;> cases u <;> cases v <;> cases hu <;> cases hv <;> fin_cases j <;> simp
      · cases u
        cases v
        exact absurd rfl huv

-- Every player's payoffs at distinct leaves differ, the tree has a chance node, and both choices
-- of player `0` are subgame perfect.
example : (∀ u v : Node chanceGame, u ≠ v → ∀ p q : Fin 2 → ℝ, u.subtree = .leaf p →
      v.subtree = .leaf q → ∀ j, p j ≠ q j) ∧
    ¬ ∃! σ, IsSubgamePerfect chanceGame σ := by
  refine ⟨chanceGame_payoffs, ?_⟩
  rintro ⟨σ, -, hσ⟩
  have h := congrArg (fun τ : ∀ i, Strategy chanceGame i => (τ 0).1 rfl)
    ((hσ _ (chanceProfile_isBackwardInduction 0).isSubgamePerfect).trans
      (hσ _ (chanceProfile_isBackwardInduction 1).isSubgamePerfect).symm)
  change (0 : Fin 2) = 1 at h
  exact absurd h (by decide)

end MathlibExtTest.GameTheory.SubgamePerfectUniqueness
