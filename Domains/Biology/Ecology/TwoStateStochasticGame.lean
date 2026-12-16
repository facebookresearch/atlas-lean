/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.KolmogorovCycleNecessity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Real

import Domains.Economics.InputOutput.LeontiefNeumann
import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.MarkovChain.AbelResolvent
import MathlibExt.Probability.MarkovChain.CesaroLimit
import MathlibExt.Probability.MarkovChainTimeReversal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Payoffs of memory-one strategies in a two-state stochastic game

Two players meet in infinitely many rounds. Each round is in one of two environmental states,
`s₁` or `s₂`, and the players play a donation game in it: cooperating (`C`) costs `c` and gives
the co-player the benefit `b₁` in `s₁` and `b₂` in `s₂`; defecting (`D`) costs and gives nothing.
A transition vector `q = (q¹_CC, q¹_CD, q¹_DD; q²_CC, q²_CD, q²_DD) ∈ [0, 1]⁶` gives the
probability `q^i_{aã}` that the next round is in `s₁` when the current round is in `s_i`
(`i = 1, 2`) with actions `a, ã ∈ {C, D}`, with `q^i_DC = q^i_CD`. A full-information memory-one
strategy `p = (p^i_{aã}) ∈ [0, 1]⁸` cooperates with probability `p^i_{aã}` in a round whose state
is `s_i` after the actions `(a, ã)` of the previous round, own action first; a no-information
strategy (`IsNoInformation`) has `p¹_{aã} = p²_{aã}` for all `a, ã ∈ {C, D}`. For `ε ∈ [0, 1]`,
a strategy `p ∈ [0, 1]⁸` played with error rate `ε` is the vector
`Domains.Biology.Ecology.AlternatingDonationGame.withErrors ε p`, with entries
`(1 - ε) p^i_{aã} + ε (1 - p^i_{aã})`; for `0 < ε < 1` they lie in `(0, 1)`
(`Domains.Biology.Ecology.AlternatingDonationGame.withErrors_mem_Ioo`).

The outcomes `ω = (s_i, a, ã)` of the rounds are indexed by `Fin 8` as `4 (i - 1) + 2 a + ã`, with
`C = 0` and `D = 1`, and so are the strategies: `p 0, …, p 3` are `p¹_CC, p¹_CD, p¹_DC, p¹_DD` and
`p 4, …, p 7` are `p²_CC, p²_CD, p²_DC, p²_DD`. Player 2's strategy `p'` (written `p̃` in the
source) is indexed from player 2's side, `p'^i_{ãa}` at `4 (i - 1) + 2 ã + a`. For `q`, `p` and
`p'` with entries in `[0, 1]`, when player 1 uses `p` and player 2 uses `p'`, the outcomes of the
rounds form the Markov chain with transition matrix `M = transitionMatrix q p p'`, whose entry
from `ω` to `ω' = (s_{i'}, a', ã')` is `x · y · ỹ`: `x` is the probability `q^i_{aã}` or
`1 - q^i_{aã}` of the state `s_{i'}`, and `y`, `ỹ` are the probabilities that the players then take
the actions `a'` and `ã'` in the new state. If `v₀` is the distribution of the first round's
outcome, `v₀ ᵥ* M ^ t` is that of round `t`.

For a real vector `v` on the outcomes, `payoff b₁ b₂ c v` is
`b₁ (v¹_CC + v¹_DC) + b₂ (v²_CC + v²_DC) - c (v¹_CC + v¹_CD + v²_CC + v²_CD)` and
`cooperationRate v` is `∑_{i = 1}^{2} (v^i_CC + (v^i_CD + v^i_DC) / 2)`; for a distribution `v` of
the outcomes they are player 1's expected payoff and the players' mean cooperation in a round with
that distribution. For a real `δ` and a real vector `v₀`, `discountedVector δ v₀ q p p'` is
`(1 - δ) v₀ (I₈ - δ M)⁻¹`, where `⁻¹` is Mathlib's matrix inverse, which is `0` for a singular
matrix. For `0 ≤ δ < 1`, `q`, `p`, `p'` with entries in `[0, 1]` and a distribution `v₀` of the
first round's outcome, it is the discounted occupation vector `(1 - δ) ∑_{t ≥ 0} δᵗ v₀ Mᵗ`
(`stationary_and_discounted_payoffs`).

## Main definitions

* `transitionMatrix q p p'`: the matrix `M` with entries `x · y · ỹ` (Equations 6–9), the
  transition matrix of the outcomes for `q`, `p`, `p'` with entries in `[0, 1]`; for such vectors,
  `stochasticMatrix` is the same matrix as a `StochasticMatrix 7`.
* `payoff b₁ b₂ c v` and `cooperationRate v`: the payoff and cooperation-rate formulas.
* `discountedVector δ v₀ q p p'`: the vector `(1 - δ) v₀ (I₈ - δ M)⁻¹`, the discounted occupation
  vector for `0 ≤ δ < 1`, `q`, `p`, `p'` with entries in `[0, 1]` and a distribution `v₀`.
* `IsNoInformation p`: `p¹_{aã} = p²_{aã}` for all `a, ã ∈ {C, D}`.

## Main results

* `transitionMatrix_mem_rowStochastic`: for `q`, `p`, `p'` with entries in `[0, 1]`, the matrix
  `M` is row-stochastic.
* `stationary_and_discounted_payoffs`: for `q`, `p`, `p'` with entries in `[0, 1]`, `M` is
  row-stochastic; if moreover every entry of `p` and of `p'` lies in `(0, 1)` and
  `q ≠ (1, 1, 1; 0, 0, 0)`, then `M` has exactly one stationary distribution `v`, and for every
  real vector `v₀` with `∑ ω, v₀ ω = 1` the averages over `t < n` of
  `payoff b₁ b₂ c (v₀ ᵥ* M ^ t)` and of `cooperationRate (v₀ ᵥ* M ^ t)` tend to
  `payoff b₁ b₂ c v` and `cooperationRate v` as `n → ∞`; for `0 ≤ δ < 1` and every real vector
  `v₀`, the series `∑ₜ (1 - δ) v₀ (δ M)ᵗ` sums to `discountedVector δ v₀ q p p'`, the series
  `∑ₜ (1 - δ) δᵗ · payoff b₁ b₂ c (v₀ ᵥ* M ^ t)` and the same with `cooperationRate` sum to the
  two formulas at that vector, and the vector is nonnegative with entries summing to `1` when `v₀`
  is.

## Implementation notes

The uniqueness rests on reachability. With every entry of `p` and `p'` in `(0, 1)`, an outcome
`ω'` follows an outcome `ω` with positive probability exactly when `x > 0`: given the next state,
every action profile follows. If some entry of `q¹` is below `1`, the outcome `(s₂, C, C)` is
reached from every outcome in at most two steps; if some entry of `q²` is positive, `(s₁, C, C)`
is. For `q ∈ [0, 1]⁶`, one of the two holds unless `q = (1, 1, 1; 0, 0, 0)`, where both states are
absorbing. The second state may still be absorbing alone, as for `q = 0`.

## References

* M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, "The effect of environmental
  information on evolution of cooperation in stochastic games", Nature Communications 14 (2023),
  4153, Results (Equations 1–3) and Methods, "Calculation of payoffs in stochastic games",
  Equations 5–12. https://doi.org/10.1038/s41467-023-39625-9
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Domains.Biology.Ecology.TwoStateStochasticGame

/-- **Transition matrix of the two-state stochastic game with memory-one strategies.** Outcomes
`ω = (s_i, a, ã)` of a round, with state `s_i` (`i ∈ {1, 2}`) and actions `a` of player 1 and `ã`
of player 2 (`a, ã ∈ {C, D}`), are indexed by `Fin 8` as `4 (i - 1) + 2 a + ã` with `C = 0` and
`D = 1`. For real vectors `q = (q¹_CC, q¹_CD, q¹_DD; q²_CC, q²_CD, q²_DD)` on `Fin 6` (indexed
`0, …, 5` in this order), with the convention `q^i_DC = q^i_CD`, and `p`, `p'` on `Fin 8`, with
`p^i_{aã}` at `4 (i - 1) + 2 a + ã` and `p'^i_{ãa}` at `4 (i - 1) + 2 ã + a` (each player's own
action first), the entry of `transitionMatrix q p p'` from `ω = (s_i, a, ã)` to
`ω' = (s_{i'}, a', ã')` (`i, i' ∈ {1, 2}`, `a, ã, a', ã' ∈ {C, D}`) is `x · y · ỹ`, where `x` is
`q^i_{aã}` if `i' = 1` and `1 - q^i_{aã}` if `i' = 2`, `y` is `p^{i'}_{aã}` if `a' = C` and
`1 - p^{i'}_{aã}` if `a' = D`, and `ỹ` is `p'^{i'}_{ãa}` if `ã' = C` and `1 - p'^{i'}_{ãa}` if
`ã' = D`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, Equations 6–9. -/
def transitionMatrix (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  -- `q^i_{aã}` is at index `3 (i - 1) + k` of `q`, where `k ∈ {0, 1, 2}` is the number of `D`
  -- among `a` and `ã`
  let qIdx : Fin 8 → Fin 6 := ![0, 1, 1, 2, 3, 4, 4, 5]
  -- the outcome `(s_i, ã, a)` of `ω = (s_i, a, ã)`: the same round, player 2's action first
  let swap : Fin 8 → Fin 8 := ![0, 2, 1, 3, 4, 6, 5, 7]
  -- the outcome `(s_{i'}, a, ã)`: the actions of `ω` in the state `s_{i'}` of `ω'`
  let atState : Fin 8 → Fin 8 → Fin 8 := fun ω ω' => ω' / 4 * 4 + ω % 4
  of fun ω ω' =>
    (if ω' < 4 then q (qIdx ω) else 1 - q (qIdx ω)) *
      (if ω' % 4 < 2 then p (atState ω ω') else 1 - p (atState ω ω')) *
        (if ω' % 2 = 0 then p' (atState (swap ω) ω') else 1 - p' (atState (swap ω) ω'))

/-- **Payoff formula of the two-state stochastic game.** For real numbers `b₁`, `b₂`, `c` and a
real vector `v` on the eight outcomes, indexed as in `transitionMatrix` (`v^i_{aã}` at
`4 (i - 1) + 2 a + ã` for `i ∈ {1, 2}` and `a, ã ∈ {C, D}`, with `C = 0` and `D = 1`),
`payoff b₁ b₂ c v = b₁ (v¹_CC + v¹_DC) + b₂ (v²_CC + v²_DC) - c (v¹_CC + v¹_CD + v²_CC + v²_CD)`,
that is `b₁ (v 0 + v 2) + b₂ (v 4 + v 6) - c (v 0 + v 1 + v 4 + v 5)`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, Equation 10. -/
def payoff (b₁ b₂ c : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  b₁ * (v 0 + v 2) + b₂ * (v 4 + v 6) - c * (v 0 + v 1 + v 4 + v 5)

/-- **Cooperation-rate formula of the two-state stochastic game.** For a real vector `v` on the
eight outcomes, indexed as in `transitionMatrix` (`v^i_{aã}` at `4 (i - 1) + 2 a + ã` for
`i ∈ {1, 2}` and `a, ã ∈ {C, D}`, with `C = 0` and `D = 1`),
`cooperationRate v = ∑_{i = 1}^{2} (v^i_CC + (v^i_CD + v^i_DC) / 2)`, that is
`v 0 + (v 1 + v 2) / 2 + (v 4 + (v 5 + v 6) / 2)`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, Equation 11. -/
noncomputable def cooperationRate (v : Fin 8 → ℝ) : ℝ :=
  v 0 + (v 1 + v 2) / 2 + (v 4 + (v 5 + v 6) / 2)

/-- **Discounted-vector formula of the two-state stochastic game.** For a real number `δ`, a real
vector `v₀` on the eight outcomes and real vectors `q`, `p`, `p'` as in `transitionMatrix`,
`discountedVector δ v₀ q p p' = (1 - δ) v₀ (I₈ - δ M)⁻¹`, where `M = transitionMatrix q p p'`,
`I₈` is the identity matrix and `⁻¹` is Mathlib's matrix inverse, which is `0` for a singular
matrix.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, Equation 12. -/
noncomputable def discountedVector (δ : ℝ) (v₀ : Fin 8 → ℝ) (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) :
    Fin 8 → ℝ :=
  (1 - δ) • (v₀ ᵥ* (1 - δ • transitionMatrix q p p')⁻¹)

/-- **No-information strategy in the two-state stochastic game.** A real vector `p` on the eight
outcomes, indexed as in `transitionMatrix` (`p^i_{aã}` at `4 (i - 1) + 2 a + ã` for `i ∈ {1, 2}`
and `a, ã ∈ {C, D}`, with `C = 0` and `D = 1`), is no-information when `p¹_{aã} = p²_{aã}` for all
`a, ã ∈ {C, D}`: `p 0 = p 4`, `p 1 = p 5`, `p 2 = p 6` and `p 3 = p 7`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Results (Equations 2–3) and Methods, Equation 5. -/
def IsNoInformation (p : Fin 8 → ℝ) : Prop :=
  p 0 = p 4 ∧ p 1 = p 5 ∧ p 2 = p 6 ∧ p 3 = p 7

/-! ### The transition matrix -/

section TransitionMatrix

variable {q : Fin 6 → ℝ} {p p' : Fin 8 → ℝ}

private theorem ite_mem_Icc {c : Prop} [Decidable c] {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (if c then x else 1 - x) ∈ Icc (0 : ℝ) 1 := by
  split_ifs
  exacts [hx, Icc.one_sub_mem hx]

private theorem ite_pos_of_mem_Ioo {c : Prop} [Decidable c] {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < (if c then x else 1 - x) := by
  split_ifs
  exacts [hx.1, (Ioo.one_sub_mem hx).1]

private theorem transitionMatrix_apply (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) (ω ω' : Fin 8) :
    transitionMatrix q p p' ω ω' =
      (if ω' < 4 then q (![0, 1, 1, 2, 3, 4, 4, 5] ω) else 1 - q (![0, 1, 1, 2, 3, 4, 4, 5] ω)) *
        (if ω' % 4 < 2 then p (ω' / 4 * 4 + ω % 4) else 1 - p (ω' / 4 * 4 + ω % 4)) *
          (if ω' % 2 = 0 then p' (ω' / 4 * 4 + (![0, 2, 1, 3, 4, 6, 5, 7] : Fin 8 → Fin 8) ω % 4)
            else 1 - p' (ω' / 4 * 4 + (![0, 2, 1, 3, 4, 6, 5, 7] : Fin 8 → Fin 8) ω % 4)) :=
  rfl

private theorem sum_transitionMatrix_row (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) (ω : Fin 8) :
    ∑ ω', transitionMatrix q p p' ω ω' = 1 := by
  fin_cases ω <;> simp [transitionMatrix, Fin.sum_univ_eight] <;> ring

/-- **The transition matrix of the two-state stochastic game is stochastic.** Let `q` be a real
vector on `Fin 6` and `p`, `p'` real vectors on `Fin 8`, all with entries in `[0, 1]`. Then
`transitionMatrix q p p'` is row-stochastic: its entries are nonnegative and each of its rows sums
to `1`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, Equations 6–9, where the entries are transition probabilities; the row
sums are derived here, as `x`, `y` and `ỹ` each sum to `1` over their two cases. -/
theorem transitionMatrix_mem_rowStochastic (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1)
    (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (hp' : ∀ k, p' k ∈ Icc (0 : ℝ) 1) :
    transitionMatrix q p p' ∈ rowStochastic ℝ (Fin 8) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun ω ω' => ?_, sum_transitionMatrix_row q p p'⟩
  rw [transitionMatrix_apply]
  exact mul_nonneg (mul_nonneg (ite_mem_Icc (hq _)).1 (ite_mem_Icc (hp _)).1)
    (ite_mem_Icc (hp' _)).1

/-- **Stochastic matrix of the two-state stochastic game.** For real vectors `q` on `Fin 6` and
`p`, `p'` on `Fin 8` with all entries in `[0, 1]` (hypotheses `hq`, `hp`, `hp'`),
`stochasticMatrix hq hp hp'` is the `StochasticMatrix 7`, on the eight outcomes `Fin (7 + 1)`,
whose entries are those of `transitionMatrix q p p'`, with the proofs of nonnegativity and of the
row sums from `transitionMatrix_mem_rowStochastic`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, Equations 6–9. -/
def stochasticMatrix (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1)
    (hp' : ∀ k, p' k ∈ Icc (0 : ℝ) 1) : StochasticMatrix 7 where
  prob := transitionMatrix q p p'
  nonneg _ _ := nonneg_of_mem_rowStochastic (transitionMatrix_mem_rowStochastic hq hp hp')
  row_sum := sum_row_of_mem_rowStochastic (transitionMatrix_mem_rowStochastic hq hp hp')

/-! ### A state reached from every outcome -/

private theorem transitionMatrix_pos (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1)
    (hp' : ∀ k, p' k ∈ Ioo (0 : ℝ) 1) {ω ω' : Fin 8}
    (h : 0 < if ω' < 4 then q (![0, 1, 1, 2, 3, 4, 4, 5] ω)
      else 1 - q (![0, 1, 1, 2, 3, 4, 4, 5] ω)) :
    0 < transitionMatrix q p p' ω ω' := by
  rw [transitionMatrix_apply]
  exact mul_pos (mul_pos h (ite_pos_of_mem_Ioo (hp _))) (ite_pos_of_mem_Ioo (hp' _))

/- For `q ∈ [0, 1]⁶` and every entry of `p` and `p'` in `(0, 1)`: if some entry `q²_{aã}` of `q`
(index `k ≥ 3`) is positive, the outcome `(s₁, C, C)` (index `0`) is reached from every outcome
along transitions of positive probability, in at most two steps. -/
private theorem reflTransGen_zero (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1)
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (hp' : ∀ k, p' k ∈ Ioo (0 : ℝ) 1) {k : Fin 6}
    (hk : 3 ≤ k) (hqk : 0 < q k) (ω : Fin 8) :
    Relation.ReflTransGen (fun a b => 0 < transitionMatrix q p p' a b) ω 0 := by
  obtain ⟨ωk, hωk, hkω⟩ : ∃ ωk : Fin 8, ¬ ωk < 4 ∧
      (![0, 1, 1, 2, 3, 4, 4, 5] : Fin 8 → Fin 6) ωk = k := by
    fin_cases k
    all_goals first
      | exact absurd hk (by decide)
      | exact ⟨4, by decide, rfl⟩
      | exact ⟨5, by decide, rfl⟩
      | exact ⟨7, by decide, rfl⟩
  have hlast : 0 < transitionMatrix q p p' ωk 0 :=
    transitionMatrix_pos hp hp' (by rw [ite_eq_left (by decide), hkω]; exact hqk)
  by_cases h0 : 0 < q (![0, 1, 1, 2, 3, 4, 4, 5] ω)
  · exact .single (transitionMatrix_pos hp hp' (by rw [ite_eq_left (by decide)]; exact h0))
  · have hq0 : q (![0, 1, 1, 2, 3, 4, 4, 5] ω) = 0 := le_antisymm (not_lt.1 h0) (hq _).1
    have hfirst : 0 < transitionMatrix q p p' ω ωk :=
      transitionMatrix_pos hp hp' (by rw [ite_eq_right hωk, hq0]; norm_num)
    exact .tail (.single hfirst) hlast

/- For `q ∈ [0, 1]⁶` and every entry of `p` and `p'` in `(0, 1)`: if some entry `q¹_{aã}` of `q`
(index `k < 3`) is below `1`, the outcome `(s₂, C, C)` (index `4`) is reached from every outcome
along transitions of positive probability, in at most two steps. -/
private theorem reflTransGen_four (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1)
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (hp' : ∀ k, p' k ∈ Ioo (0 : ℝ) 1) {k : Fin 6}
    (hk : k < 3) (hqk : q k < 1) (ω : Fin 8) :
    Relation.ReflTransGen (fun a b => 0 < transitionMatrix q p p' a b) ω 4 := by
  obtain ⟨ωk, hωk, hkω⟩ : ∃ ωk : Fin 8, ωk < 4 ∧
      (![0, 1, 1, 2, 3, 4, 4, 5] : Fin 8 → Fin 6) ωk = k := by
    fin_cases k
    all_goals first
      | exact absurd hk (by decide)
      | exact ⟨0, by decide, rfl⟩
      | exact ⟨1, by decide, rfl⟩
      | exact ⟨3, by decide, rfl⟩
  have hlast : 0 < transitionMatrix q p p' ωk 4 :=
    transitionMatrix_pos hp hp' (by rw [ite_eq_right (by decide), hkω]; linarith)
  by_cases h1 : q (![0, 1, 1, 2, 3, 4, 4, 5] ω) < 1
  · exact .single (transitionMatrix_pos hp hp' (by rw [ite_eq_right (by decide)]; linarith))
  · have hq1 : q (![0, 1, 1, 2, 3, 4, 4, 5] ω) = 1 := le_antisymm (hq _).2 (not_lt.1 h1)
    have hfirst : 0 < transitionMatrix q p p' ω ωk :=
      transitionMatrix_pos hp hp' (by rw [ite_eq_left hωk, hq1]; norm_num)
    exact .tail (.single hfirst) hlast

/- For `q ∈ [0, 1]⁶` other than `(1, 1, 1; 0, 0, 0)` and every entry of `p` and `p'` in `(0, 1)`,
some outcome is reached from every outcome with positive probability. -/
private theorem exists_reachable (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1)
    (hp : ∀ k, p k ∈ Ioo (0 : ℝ) 1) (hp' : ∀ k, p' k ∈ Ioo (0 : ℝ) 1)
    (hq₁ : q ≠ ![1, 1, 1, 0, 0, 0]) :
    ∃ r, ∀ ω, ∃ n, 0 < (transitionMatrix q p p' ^ n) ω r := by
  have hP := transitionMatrix_mem_rowStochastic hq (fun k => Ioo_subset_Icc_self (hp k))
    (fun k => Ioo_subset_Icc_self (hp' k))
  have hreach : ∀ r, (∀ ω, Relation.ReflTransGen (fun a b => 0 < transitionMatrix q p p' a b)
      ω r) → ∀ ω, ∃ n, 0 < (transitionMatrix q p p' ^ n) ω r := fun r h ω =>
    (exists_pow_apply_pos_iff_reflTransGen (fun _ _ => nonneg_of_mem_rowStochastic hP) ω r).2
      (h ω)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hq₁
  by_cases hk3 : k < 3
  · refine ⟨4, hreach 4 (reflTransGen_four hq hp hp' hk3 ?_)⟩
    have hk1 : q k ≠ 1 := by
      fin_cases k <;> simp_all
    exact lt_of_le_of_ne (hq k).2 hk1
  · refine ⟨0, hreach 0 (reflTransGen_zero hq hp hp' (not_lt.1 hk3) ?_)⟩
    have hk0 : q k ≠ 0 := by
      fin_cases k <;> simp_all
    exact lt_of_le_of_ne (hq k).1 (Ne.symm hk0)

end TransitionMatrix

/-! ### Payoffs as dot products -/

-- The payoff and the cooperation rate are linear in the outcome vector.
private theorem payoff_eq_dotProduct (b₁ b₂ c : ℝ) (v : Fin 8 → ℝ) :
    payoff b₁ b₂ c v = ![b₁ - c, -c, b₁, 0, b₂ - c, -c, b₂, 0] ⬝ᵥ v := by
  simp [payoff, dotProduct, Fin.sum_univ_eight]
  ring

private theorem cooperationRate_eq_dotProduct (v : Fin 8 → ℝ) :
    cooperationRate v = ![1, 1 / 2, 1 / 2, 0, 1, 1 / 2, 1 / 2, 0] ⬝ᵥ v := by
  simp [cooperationRate, dotProduct, Fin.sum_univ_eight]
  ring

/-! ### The main theorem -/

/- For a row-stochastic `P` and `0 ≤ δ < 1`, the series `∑ₜ (1 - δ) v₀ (δ P)ᵗ` sums to
`(1 - δ) v₀ (1 - δ P)⁻¹`: the Neumann series of `δ P`, whose row sums are `δ < 1`. -/
private theorem hasSum_discounted {P : Matrix (Fin 8) (Fin 8) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin 8)) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v₀ : Fin 8 → ℝ) :
    HasSum (fun t : ℕ => (1 - δ) • (v₀ ᵥ* (δ • P) ^ t)) ((1 - δ) • (v₀ ᵥ* (1 - δ • P)⁻¹)) := by
  have hA0 : ∀ i j, 0 ≤ (δ • P) i j := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hδ₀ (nonneg_of_mem_rowStochastic hP)
  have hrow : ∀ i, ∑ j, (δ • P) i j < 1 := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP,
      mul_one]
    exact hδ₁
  have hsum := MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one hA0 hrow
  refine HasSum.const_smul (1 - δ) (Pi.hasSum.2 fun j => ?_)
  simp only [vecMul, dotProduct]
  exact hasSum_sum fun i _ =>
    ((Pi.hasSum.1 (Pi.hasSum.1 hsum i)) j).mul_left (v₀ i)

/- For a row-stochastic `P` and `0 ≤ δ < 1`, the series `∑ₜ (1 - δ) δᵗ (u ⬝ᵥ (v₀ ᵥ* P ^ t))`
sums to `u ⬝ᵥ ((1 - δ) v₀ (1 - δ P)⁻¹)`. -/
private theorem hasSum_discounted_dotProduct {P : Matrix (Fin 8) (Fin 8) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin 8)) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v₀ u : Fin 8 → ℝ) :
    HasSum (fun t : ℕ => (1 - δ) * δ ^ t * (u ⬝ᵥ (v₀ ᵥ* P ^ t)))
      (u ⬝ᵥ ((1 - δ) • (v₀ ᵥ* (1 - δ • P)⁻¹))) := by
  have h := hasSum_discounted hP hδ₀ hδ₁ v₀
  have h' : HasSum (fun t : ℕ => u ⬝ᵥ ((1 - δ) • (v₀ ᵥ* (δ • P) ^ t)))
      (u ⬝ᵥ ((1 - δ) • (v₀ ᵥ* (1 - δ • P)⁻¹))) := by
    simp only [dotProduct]
    exact hasSum_sum fun i _ => ((Pi.hasSum.1 h) i).mul_left (u i)
  refine h'.congr_fun fun t => ?_
  rw [smul_pow, vecMul_smul, smul_smul, dotProduct_smul, smul_eq_mul]

/-- **Long-run and discounted payoffs in the two-state stochastic game.** Let `b₁`, `b₂`, `c` be
real numbers, `q` a real vector on `Fin 6` and `p`, `p'` real vectors on `Fin 8`, all with entries
in `[0, 1]`, and let `M = transitionMatrix q p p'`, with the outcomes and the vectors indexed as
there. Then:

* `M` is row-stochastic;
* if every entry of `p` and of `p'` lies in the open interval `(0, 1)`, as for the strategies
  `withErrors ε p₀` and `withErrors ε p₀'` played with error rate `0 < ε < 1` by players with
  strategies `p₀`, `p₀'` with entries in `[0, 1]`
  (`Domains.Biology.Ecology.AlternatingDonationGame.withErrors_mem_Ioo`), and
  `q ≠ (1, 1, 1; 0, 0, 0)`, then `M` has exactly one stationary distribution `v`
  (`StochasticMatrix.IsStationary` for `stochasticMatrix hq hp hp'`), and for every real vector
  `v₀` with `∑ ω, v₀ ω = 1` the averages `n⁻¹ ∑_{t < n} payoff b₁ b₂ c (v₀ ᵥ* M ^ t)` and
  `n⁻¹ ∑_{t < n} cooperationRate (v₀ ᵥ* M ^ t)` tend to `payoff b₁ b₂ c v` and
  `cooperationRate v` as `n → ∞`;
* for `0 ≤ δ < 1` and every real vector `v₀`, the series `∑_{t ≥ 0} (1 - δ) v₀ (δ M)ᵗ` sums to
  `discountedVector δ v₀ q p p' = (1 - δ) v₀ (I₈ - δ M)⁻¹`, the series
  `∑_{t ≥ 0} (1 - δ) δᵗ payoff b₁ b₂ c (v₀ ᵥ* M ^ t)` and
  `∑_{t ≥ 0} (1 - δ) δᵗ cooperationRate (v₀ ᵥ* M ^ t)` sum to `payoff b₁ b₂ c` and
  `cooperationRate` of that vector, and if `v₀` is nonnegative with `∑ ω, v₀ ω = 1`, so is that
  vector.

When `v₀` is the distribution of the first round's outcome, `v₀ ᵥ* M ^ t` is the distribution of
the outcome of round `t`, so the limits are player 1's long-run payoff and the players' long-run
cooperation rate, and the sums are the normalized discounted payoff and cooperation rate with
continuation probability `δ`.

Source: M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications
14 (2023), 4153, Methods, "Calculation of payoffs in stochastic games", Equations 6–12, which
state the uniqueness of the stationary distribution for strategies with errors and
`q ≠ (1, 1, 1, 0, 0, 0)`, the payoff and cooperation-rate formulas and the discounted vector. The
proofs are derived here: the existence from
`MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary`, the uniqueness from an
outcome reached from every outcome
(`MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable`), the limits from
`MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow`, the series
from the Neumann series `MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one`, and the
probability vector from
`MathlibExt.Probability.AbelResolvent.vecMul_smul_inv_one_sub_smul_nonneg_and_sum_eq_one`. -/
theorem stationary_and_discounted_payoffs (b₁ b₂ c : ℝ) {q : Fin 6 → ℝ} {p p' : Fin 8 → ℝ}
    (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1)
    (hp' : ∀ k, p' k ∈ Icc (0 : ℝ) 1) :
    transitionMatrix q p p' ∈ rowStochastic ℝ (Fin 8) ∧
    ((∀ k, p k ∈ Ioo (0 : ℝ) 1) → (∀ k, p' k ∈ Ioo (0 : ℝ) 1) → q ≠ ![1, 1, 1, 0, 0, 0] →
      (∃! v : StochasticMatrix.Distribution 7, (stochasticMatrix hq hp hp').IsStationary v) ∧
      ∀ v : StochasticMatrix.Distribution 7, (stochasticMatrix hq hp hp').IsStationary v →
        ∀ v₀ : Fin 8 → ℝ, ∑ ω, v₀ ω = 1 →
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
              payoff b₁ b₂ c (v₀ ᵥ* transitionMatrix q p p' ^ t)) atTop
            (𝓝 (payoff b₁ b₂ c v.val)) ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
              cooperationRate (v₀ ᵥ* transitionMatrix q p p' ^ t)) atTop
            (𝓝 (cooperationRate v.val))) ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 → ∀ v₀ : Fin 8 → ℝ,
      HasSum (fun t : ℕ => (1 - δ) • (v₀ ᵥ* (δ • transitionMatrix q p p') ^ t))
        (discountedVector δ v₀ q p p') ∧
      HasSum (fun t : ℕ => (1 - δ) * δ ^ t * payoff b₁ b₂ c (v₀ ᵥ* transitionMatrix q p p' ^ t))
        (payoff b₁ b₂ c (discountedVector δ v₀ q p p')) ∧
      HasSum (fun t : ℕ =>
          (1 - δ) * δ ^ t * cooperationRate (v₀ ᵥ* transitionMatrix q p p' ^ t))
        (cooperationRate (discountedVector δ v₀ q p p')) ∧
      ((∀ ω, 0 ≤ v₀ ω) → ∑ ω, v₀ ω = 1 →
        (∀ ω, 0 ≤ discountedVector δ v₀ q p p' ω) ∧ ∑ ω, discountedVector δ v₀ q p p' ω = 1) := by
  have hP := transitionMatrix_mem_rowStochastic hq hp hp'
  refine ⟨hP, fun hpo hp'o hq₁ => ?_, fun δ hδ₀ hδ₁ v₀ => ?_⟩
  · obtain ⟨r, hr⟩ := exists_reachable hq hpo hp'o hq₁
    obtain ⟨π, hπ0, hπ1, hπP⟩ :=
      MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
    -- Every real vector of total mass `1` fixed by `M` is `π`.
    have huniq : ∀ w : Fin 8 → ℝ, ∑ i, w i = 1 → w ᵥ* transitionMatrix q p p' = w → w = π :=
      fun w hw1 hw =>
        MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable hP hr hw hw1 hπP
          hπ1
    refine ⟨StochasticMatrix.existsUnique_isStationary_iff.2
      ⟨π, ⟨hπ0, hπ1, hπP⟩, fun w hw => huniq w hw.2.1 hw.2.2⟩, fun v hv v₀ hv₀ => ?_⟩
    have hvπ : v.val = π := huniq v.val v.sum_one (StochasticMatrix.isStationary_iff.1 hv)
    have huniq' : ∀ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        w ᵥ* transitionMatrix q p p' = w → w = v.val := fun w _ hw1 hw =>
      (huniq w hw1 hw).trans hvπ.symm
    constructor
    · simp only [payoff_eq_dotProduct]
      exact MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow hP
        huniq' hv₀ _
    · simp only [cooperationRate_eq_dotProduct]
      exact MathlibExt.Probability.CesaroLimit.tendsto_inv_mul_sum_range_dotProduct_vecMul_pow hP
        huniq' hv₀ _
  · refine ⟨hasSum_discounted hP hδ₀ hδ₁ v₀, ?_, ?_, fun hv₀ hv₀1 => ?_⟩
    · simp only [payoff_eq_dotProduct]
      exact hasSum_discounted_dotProduct hP hδ₀ hδ₁ v₀ _
    · simp only [cooperationRate_eq_dotProduct]
      exact hasSum_discounted_dotProduct hP hδ₀ hδ₁ v₀ _
    · -- `(1 - δ) v₀ (1 - δ M)⁻¹` is the Abel mean of `v₀` with `u = 1 - δ`.
      have h :=
        MathlibExt.Probability.AbelResolvent.vecMul_smul_inv_one_sub_smul_nonneg_and_sum_eq_one hP
          (u := 1 - δ) (by linarith) (by linarith) hv₀ hv₀1
      rw [sub_sub_cancel, vecMul_smul] at h
      exact h

end Domains.Biology.Ecology.TwoStateStochasticGame
