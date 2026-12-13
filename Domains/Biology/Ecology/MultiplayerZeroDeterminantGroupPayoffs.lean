/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payoffs in groups of zero-determinant strategists

In the iterated game of `n ≥ 2` players, let every player `i` use a zero-determinant strategy
with baseline `l i` and slope `s i`, with `(n - 1) s i ≠ -1`, and let the players' mean payoffs
converge to long-run payoffs `π i`. With `κ i = (n - 1)(1 - s i) / (1 + (n - 1) s i)`, Hilbe, Wu,
Traulsen and Nowak show that `π i = (1 + κ i) Σ / n - κ i l i`, where `Σ` is the total payoff,
and that the mean payoff `Σ / n` is the `κ`-weighted mean of the baselines when `∑ κ ≠ 0`, which
determines every payoff.

## Main results

* `zeroDeterminant_group_payoffs`: the theorem.

## Implementation notes

Each player's enforced relation `(Σ - π i) / (n - 1) = s i π i + (1 - s i) l i` is part 1 of
`MultiplayerZeroDeterminantStrategy.zeroDeterminant_payoff_relations`
(`MultiplayerZeroDeterminantStrategy.IsZeroDeterminant.coplayer_eq_of_tendsto`). It gives
`(1 + (n - 1) s i) π i = Σ - (n - 1)(1 - s i) l i`; dividing by `1 + (n - 1) s i` and summing over
the players gives the rest. With equal baselines and slopes, `s ≠ 1`, the mean is the baseline and
every payoff is the baseline, part 2 of `zeroDeterminant_payoff_relations`.

## References

* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, *Evolutionary performance of zero-determinant
  strategies in multiplayer games*, J. Theor. Biol. 374 (2015), 115–124, Section 2.2,
  Eqs. (3)–(4), and Appendix A.2, Eqs. (13)–(18). https://doi.org/10.1016/j.jtbi.2015.03.032
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultiplayerZeroDeterminantGroupPayoffs

open Finset Filter Topology
open Domains.Biology.Ecology.IteratedMultiplayerDilemma
open Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy

variable {n : ℕ}

/-- **Payoffs in groups of zero-determinant strategists.** Let `n ≥ 2` players play the iterated
game with stage payoffs `a j` for a cooperator and `b j` for a defector when `j` co-players
cooperate. Let every player `i` use (`IsMemoryOne`) a zero-determinant strategy `p i` with baseline
`l i`, slope `s i` and convergence factor `φ i` (`IsZeroDeterminant`), where
$(n - 1) s_i \ne -1$, and let every player's mean payoff over the first `N` rounds converge to a
long-run payoff $\pi_i$. Let $\Sigma = \sum_j \pi_j$ and
$\kappa_i = \frac{(n - 1)(1 - s_i)}{1 + (n - 1) s_i}$. Then for every player $i$:

1. $1 + \kappa_i = \frac{n}{1 + (n - 1) s_i}$, and
   $\pi_i = (1 + \kappa_i)\,\Sigma / n - \kappa_i l_i$;
2. if $\sum_j \kappa_j \ne 0$, the mean payoff is
   $\Sigma / n = \sum_j \kappa_j l_j / \sum_j \kappa_j$, and
   $\pi_i = (1 + \kappa_i) \frac{\sum_j \kappa_j l_j}{\sum_j \kappa_j} - \kappa_i l_i$.

The long-run payoffs are taken as limits of `meanPayoff`, as in
`MultiplayerZeroDeterminantStrategy.zeroDeterminant_payoff_relations`; players are indexed by
`Fin n`.

Source's version: Hilbe, Wu, Traulsen and Nowak derive the formulas for $\pi_i$ and $\Sigma / n$
from the enforced relations of the players, without stating the conditions
$(n - 1) s_i \ne -1$ and $\sum_j \kappa_j \ne 0$ under which their divisions are defined; these are
added here.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124,
Section 2.2, Eqs. (3)–(4), and Appendix A.2, Eqs. (13)–(18), read in PMC4425415. -/
theorem zeroDeterminant_group_payoffs (hn : 2 ≤ n) (a b : ℕ → ℝ) (p : Fin n → Bool → ℕ → ℝ)
    (l s φ : Fin n → ℝ) (hp : ∀ i, IsZeroDeterminant n a b (p i) (l i) (s i) (φ i))
    (hs : ∀ i, ((n : ℝ) - 1) * s i ≠ -1) (σ : Fin n → Strategy n)
    (hσ : ∀ i, IsMemoryOne i (p i) (σ i)) (π : Fin n → ℝ)
    (hπ : ∀ i, Tendsto (fun N => meanPayoff a b σ N i) atTop (𝓝 (π i))) :
    let κ := fun i => ((n : ℝ) - 1) * (1 - s i) / (1 + ((n : ℝ) - 1) * s i)
    (∀ i, 1 + κ i = n / (1 + ((n : ℝ) - 1) * s i) ∧
      π i = (1 + κ i) * (∑ j, π j) / n - κ i * l i) ∧
    (∑ j, κ j ≠ 0 → (∑ j, π j) / n = (∑ j, κ j * l j) / ∑ j, κ j ∧
      ∀ i, π i = (1 + κ i) * ((∑ j, κ j * l j) / ∑ j, κ j) - κ i * l i) := by
  intro κ
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd (i : Fin n) : 1 + ((n : ℝ) - 1) * s i ≠ 0 := fun h => hs i (by linarith)
  -- The enforced relation of player `i`, in terms of the total payoff.
  have hrel (i : Fin n) : (∑ j, π j) - π i = ((n : ℝ) - 1) * (s i * π i + (1 - s i) * l i) := by
    have h := (hp i).coplayer_eq_of_tendsto hn σ (hσ i) hπ
    rw [div_eq_iff hn1] at h
    rw [← add_sum_erase _ _ (mem_univ i), h]
    ring
  have hκ (i : Fin n) : 1 + κ i = n / (1 + ((n : ℝ) - 1) * s i) := by
    simp only [κ]
    field_simp [hd i]
    ring
  have hπi (i : Fin n) : π i = (1 + κ i) * (∑ j, π j) / n - κ i * l i := by
    simp only [κ]
    field_simp [hd i]
    linear_combination (-(n : ℝ)) * hrel i
  refine ⟨fun i => ⟨hκ i, hπi i⟩, fun hsum => ?_⟩
  -- Summing the formulas of the players.
  have hmean : (∑ j, π j) / n = (∑ j, κ j * l j) / ∑ j, κ j := by
    have htot : ∑ i, π i = ∑ i, ((1 + κ i) * (∑ j, π j) / n - κ i * l i) :=
      sum_congr rfl fun i _ => hπi i
    rw [sum_sub_distrib, ← sum_div, ← sum_mul, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at htot
    set T := ∑ j, π j
    set K := ∑ j, κ j
    set W := ∑ j, κ j * l j
    have h2 : T * K = n * W := by
      field_simp at htot
      linear_combination (-1 : ℝ) * htot
    rw [div_eq_div_iff hn0 hsum]
    linear_combination h2
  refine ⟨hmean, fun i => ?_⟩
  rw [← hmean, hπi i]
  ring

end Domains.Biology.Ecology.MultiplayerZeroDeterminantGroupPayoffs
