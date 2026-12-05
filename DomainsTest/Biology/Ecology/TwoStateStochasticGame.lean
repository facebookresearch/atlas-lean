/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Domains.Biology.Ecology.TwoStateStochasticGame
import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two-state stochastic game

* Entries of the transition matrix: the index conventions for `q`, for player 1's strategy and for
  player 2's strategy, read from player 2's side, and the symmetry `q^i_DC = q^i_CD`.
* The error map turns a deterministic strategy into one with entries `1/10` and `9/10`.
* With `q = (1, 1, 1; 0, 0, 0)` both states are absorbing and the matrix has two different
  stationary distributions, so the excluded transition vector cannot be allowed.
* With `q = 0` the second state is absorbing alone, and the stationary distribution is still
  unique.
* For `δ = 0` the discounted occupation vector is the first round's distribution, and from a point
  mass at an outcome it is the discounted state visitation `visitation` of CSLibExt's Markov
  reward processes.
* With `q ≡ 1` the outcomes in `s₁` follow the four-state chain `markovMatrix` of the iterated
  prisoner's dilemma, and for no-information strategies the actions follow it in every state;
  with `b₁ = b₂ = b` the payoff is the donation-game payoff of the action marginal.
-/

namespace DomainsTest.Biology.Ecology.TwoStateStochasticGame

open Filter Matrix Set Topology Domains.Biology.Ecology.TwoStateStochasticGame
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/- From `(s₂, C, D)` to `(s₁, D, C)`: `x = q²_CD`, player 1 defects in `s₁` after `CD`
(`1 - p¹_CD`), player 2 cooperates in `s₁` after its own `D` and player 1's `C` (`p'¹_DC`). -/
example (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) :
    transitionMatrix q p p' 5 2 = q 4 * (1 - p 1) * p' 2 := by
  simp [transitionMatrix]

/- From `(s₁, C, D)` to `(s₂, D, C)`: `x = 1 - q¹_CD`, `y = 1 - p²_CD`, `ỹ = p'²_DC`. -/
example (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) :
    transitionMatrix q p p' 1 6 = (1 - q 1) * (1 - p 5) * p' 6 := by
  simp [transitionMatrix]

/- After `(s₁, D, C)` the next state uses `q¹_DC = q¹_CD`, the entry `q 1`. -/
example (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) :
    transitionMatrix q p p' 2 0 = q 1 * p 2 * p' 1 := by
  simp [transitionMatrix]

/- Each row sums to one, for any real vectors. -/
example (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) (ω : Fin 8) :
    ∑ ω', transitionMatrix q p p' ω ω' = 1 := by
  fin_cases ω <;> simp [transitionMatrix, Fin.sum_univ_eight] <;> ring

/- With error rate `1/10`, a deterministic strategy has entries `1/10` and `9/10`. -/
example : withErrors (1 / 10) ![1, 0, 0, 0, 1, 0, 0, 1] =
    ![9 / 10, 1 / 10, 1 / 10, 1 / 10, 9 / 10, 1 / 10, 1 / 10, 9 / 10] := by
  ext k
  fin_cases k <;> norm_num [withErrors]

private noncomputable def tsgHalf : Fin 8 → ℝ := fun _ => 1 / 2

private theorem tsgHalf_mem_Icc (k : Fin 8) : tsgHalf k ∈ Icc (0 : ℝ) 1 := by
  norm_num [tsgHalf]

private theorem tsgHalf_mem_Ioo (k : Fin 8) : tsgHalf k ∈ Ioo (0 : ℝ) 1 := by
  norm_num [tsgHalf]

private theorem tsgExcluded_mem_Icc (k : Fin 6) :
    (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> norm_num

/- With `q = (1, 1, 1; 0, 0, 0)` and uniformly random play, the uniform distributions on the
outcomes of `s₁` and of `s₂` are both stationary. -/
example : ∃ v w : StochasticMatrix.Distribution 7, v ≠ w ∧
    (stochasticMatrix tsgExcluded_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary v ∧
    (stochasticMatrix tsgExcluded_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary w := by
  refine ⟨⟨![1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 0, 0, 0], ?_, ?_⟩,
    ⟨![0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4], ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_eight]; norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_eight]; norm_num
  · intro h
    have := congrArg (fun v : StochasticMatrix.Distribution 7 => v.val 0) h
    norm_num at this
  · intro j
    fin_cases j <;>
      norm_num [StochasticMatrix.IsStationary, stochasticMatrix, transitionMatrix, tsgHalf,
        Fin.sum_univ_succ]
  · intro j
    fin_cases j <;>
      norm_num [StochasticMatrix.IsStationary, stochasticMatrix, transitionMatrix, tsgHalf,
        Fin.sum_univ_succ]

private theorem tsgZero_mem_Icc (k : Fin 6) : (0 : Fin 6 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
  norm_num

/- With `q = 0` only the second state is absorbing; the stationary distribution is still unique,
the uniform distribution on the outcomes of `s₂`. -/
example : ∃! v : StochasticMatrix.Distribution 7,
    (stochasticMatrix tsgZero_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary v := by
  have h := (stationary_and_discounted_payoffs 2 1 1 tsgZero_mem_Icc tsgHalf_mem_Icc
    tsgHalf_mem_Icc).2.1 tsgHalf_mem_Ioo tsgHalf_mem_Ioo (by
      intro h
      have := congrFun h 0
      norm_num at this)
  exact h.1

example : (stochasticMatrix tsgZero_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary
    ⟨![0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4], by intro i; fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_eight]; norm_num⟩ := by
  intro j
  fin_cases j <;>
    norm_num [stochasticMatrix, transitionMatrix, tsgHalf, Fin.sum_univ_succ]

/- For `δ = 0` the discounted occupation vector is the first round's distribution. -/
example (v₀ : Fin 8 → ℝ) (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) :
    discountedVector 0 v₀ q p p' = v₀ := by
  simp [discountedVector]

/- From a point mass at the outcome `ω₀`, the discounted occupation vector is the discounted state
visitation `(1 - δ) ∑ₜ δᵗ (M ^ t) ω₀ ω` of CSLibExt's Markov reward processes. -/
example {q : Fin 6 → ℝ} {p p' : Fin 8 → ℝ} (hq : ∀ k, q k ∈ Icc (0 : ℝ) 1)
    (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (hp' : ∀ k, p' k ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (ω₀ ω : Fin 8) :
    discountedVector δ (Pi.single ω₀ 1) q p p' ω =
      Cslib.Algorithms.Lean.MarkovDecision.Simplex.visitation
        (transitionMatrix_mem_rowStochastic hq hp hp') hδ₀ hδ₁ ω₀ ω := by
  have h := ((stationary_and_discounted_payoffs 0 0 0 hq hp hp').2.2 δ hδ₀ hδ₁
    (Pi.single ω₀ 1)).1
  refine tendsto_nhds_unique (((Pi.hasSum.1 h) ω).tendsto_sum_nat.congr fun n => ?_)
    (Cslib.Algorithms.Lean.MarkovDecision.Simplex.tendsto_visitation
      (transitionMatrix_mem_rowStochastic hq hp hp') hδ₀ hδ₁ ω₀ ω)
  simp [Finset.mul_sum, smul_pow]

/- With `q ≡ 1`, the outcomes in `s₁` follow the iterated prisoner's dilemma chain of the
restrictions of `p` and `p'` to `s₁`, and no outcome of `s₂` follows any outcome. -/
example (p p' : Fin 8 → ℝ) (ω ω' : Fin 4) :
    transitionMatrix (fun _ => 1) p p' (Fin.castAdd 4 ω) (Fin.castAdd 4 ω') =
        markovMatrix (fun k => p (Fin.castAdd 4 k)) (fun k => p' (Fin.castAdd 4 k)) ω ω' ∧
      transitionMatrix (fun _ => 1) p p' (Fin.castAdd 4 ω) (Fin.natAdd 4 ω') = 0 := by
  fin_cases ω <;> fin_cases ω' <;> simp [transitionMatrix, markovMatrix, yView]

/- For no-information strategies, the next actions follow the iterated prisoner's dilemma chain
from every outcome, whatever the transition vector: summing over the next state gives
`markovMatrix`, from an outcome `(s₁, ·)` as from an outcome `(s₂, ·)`. -/
example (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) (hp : IsNoInformation p) (hp' : IsNoInformation p')
    (s₀ s : Fin 4) :
    transitionMatrix q p p' (Fin.castAdd 4 s₀) (Fin.castAdd 4 s) +
        transitionMatrix q p p' (Fin.castAdd 4 s₀) (Fin.natAdd 4 s) =
      markovMatrix (fun k => p (Fin.castAdd 4 k)) (fun k => p' (Fin.castAdd 4 k)) s₀ s ∧
    transitionMatrix q p p' (Fin.natAdd 4 s₀) (Fin.castAdd 4 s) +
        transitionMatrix q p p' (Fin.natAdd 4 s₀) (Fin.natAdd 4 s) =
      markovMatrix (fun k => p (Fin.castAdd 4 k)) (fun k => p' (Fin.castAdd 4 k)) s₀ s := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  obtain ⟨h0', h1', h2', h3'⟩ := hp'
  refine ⟨?_, ?_⟩ <;> fin_cases s₀ <;> fin_cases s <;>
    simp [transitionMatrix, markovMatrix, yView, h0, h1, h2, h3, h0', h1', h2', h3'] <;> ring

/- With `b₁ = b₂ = b`, the payoff is the donation-game payoff `(R, S, T, P) = (b - c, -c, b, 0)` of
the action marginal `v^1_{aã} + v^2_{aã}`. -/
example (b c : ℝ) (v : Fin 8 → ℝ) :
    payoff b b c v = ![v 0 + v 4, v 1 + v 5, v 2 + v 6, v 3 + v 7] ⬝ᵥ payoffX (b - c) (-c) b 0 := by
  simp [payoff, payoffX, dotProduct, Fin.sum_univ_four]
  ring

end DomainsTest.Biology.Ecology.TwoStateStochasticGame
