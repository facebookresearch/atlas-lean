/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInductionNormalForm
import MathlibExt.GameTheory.PerfectInfoPayoff

/-!
# Zermelo determinacy of finite two-person win-lose games

In a finite two-player perfect-information tree, the players move alternately and every
leaf pays `1` to its labelled winner and `0` to the other player. At a pure Nash equilibrium
obtained by backward induction, the losing player cannot turn their `0` into a `1` by a
unilateral deviation. Thus the winning player's equilibrium strategy forces a win.

## References

* Anna R. Karlin and Yuval Peres, *Game Theory, Alive*, American Mathematical Society, 2017,
  Definition 1.0.2 (progressive boundedness) and Theorem 1.2.2 (p. 21). Here the current state
  is a node of a finite perfect-information tree.
* Bernhard von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*, in *Algorithmic Game Theory*, Cambridge University Press, 2007, pp. 53–78, §3.8,
  Algorithm 3.9 (backward induction for games of perfect information).
-/

public section

namespace MathlibExt.GameTheory.PerfectInfoGame

/-- **Alternating win-lose tree.** Every leaf has a winner who receives `1`, with `0` for
  the other player. Every decision node is owned by a player different from the preceding
  mover, if any. Use `none` at the root, where there is no preceding mover. -/
inductive IsAlternatingWinLose : Option (Fin 2) → PerfectInfoGame (Fin 2) → Prop where
  /-- **Win-lose leaf.** The winner receives `1` and the other player receives `0`,
  independently of who moved before this leaf. -/
  | leaf {previous payoff} (winner : Fin 2)
      (hpayoff : ∀ i, payoff i = if i = winner then 1 else 0) :
      IsAlternatingWinLose previous (.leaf payoff)
  /-- **Alternating decision node.** The mover is not the preceding mover, if present,
  and each of the `n + 1` children is alternating and win-lose with this mover as predecessor. -/
  | node {previous mover} {n : ℕ} {child : Fin (n + 1) → PerfectInfoGame (Fin 2)}
      (hne : previous ≠ some mover) (hchild : ∀ k, IsAlternatingWinLose (some mover) (child k)) :
      IsAlternatingWinLose previous (.node mover child)

private theorem payoff_of_profile {t : PerfectInfoGame (Fin 2)} (τ : Profile t)
    {previous : Option (Fin 2)} (h : IsAlternatingWinLose previous t) :
    ∃ winner : Fin 2, ∀ i, (inducedGame t).payoff i (fun j => restrict τ j) =
      if i = winner then 1 else 0 := by
  induction τ generalizing previous with
  | leaf payoff =>
    cases h with
    | leaf winner hpayoff =>
      exact ⟨winner, fun i => (inducedGame_payoff_leaf payoff _ i).trans (hpayoff i)⟩
  | node mover child a sub ih =>
    cases h with
    | node _ hchild =>
      obtain ⟨winner, hw⟩ := ih a (hchild a)
      exact ⟨winner, fun i => (inducedGame_payoff_restrict_node mover child a sub i).trans (hw i)⟩

/-- **Zermelo determinacy of finite two-person win-lose games.** In a finite
perfect-information game tree with players `Fin 2`, suppose successive decision nodes
have different movers and each leaf pays `1` to its unique winner and `0` to the other
player. Either player may move first, and the root may itself be a leaf. Some player `i`
has a pure strategy `s` such that every profile whose `i`-strategy is `s` gives `i` payoff
`1` in the induced normal form, so the reached leaf is a win for `i` regardless of the
opponent's strategy. This is the finite-tree case of Anna R. Karlin and Yuval Peres,
*Game Theory, Alive* (2017), Theorem 1.2.2 (p. 21). -/
theorem exists_winning_strategy (t : PerfectInfoGame (Fin 2)) (h : IsAlternatingWinLose none t) :
    ∃ (i : Fin 2) (s : Strategy t i), ∀ (σ : ∀ j, Strategy t j),
      σ i = s → (inducedGame t).payoff i σ = 1 := by
  have hpayoff (σ : ∀ j, Strategy t j) :
      ∃ winner : Fin 2, ∀ k, (inducedGame t).payoff k σ = if k = winner then 1 else 0 := by
    obtain ⟨winner, hw⟩ := payoff_of_profile (assemble σ) h
    have hσ : (fun j => restrict (assemble σ) j) = σ := funext (restrict_assemble σ)
    exact ⟨winner, hσ ▸ hw⟩
  obtain ⟨ρ, hNash⟩ := exists_isNash_inducedGame t
  obtain ⟨i, hi⟩ := hpayoff ρ
  refine ⟨i, ρ i, fun σ hσ => ?_⟩
  obtain ⟨j, hj⟩ := hpayoff σ
  by_cases hij : i = j
  · simpa only [ite_eq_left hij] using hj i
  · have heq : σ = Function.update ρ j (σ j) := by
      funext k
      by_cases hk : k = j
      · subst k
        rw [Function.update_self]
      · have hki : k = i := by omega
        subst k
        rwa [Function.update_of_ne hk]
    have hle := ((inducedGame t).isNash_iff_update_le ρ).mp hNash j (σ j)
    rw [← heq, hj, hi, ite_eq_left rfl, ite_eq_right (Ne.symm hij)] at hle
    exact (not_le_of_gt zero_lt_one hle).elim

end MathlibExt.GameTheory.PerfectInfoGame
