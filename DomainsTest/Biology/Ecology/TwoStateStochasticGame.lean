/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Domains.Biology.Ecology.AlternatingDonationGame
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
* The payoff and the cooperation rate of each outcome, through point masses: player 1 gets `b_i`
  when the co-player cooperates and pays `c` when it cooperates itself, and the cooperation rate
  is the fraction of the two players who cooperate.
* The error map `AlternatingDonationGame.withErrors`, on vectors indexed by the eight outcomes,
  turns a deterministic strategy into one with entries `1/10` and `9/10`, and with error rate
  `1/10` every strategy with entries in `[0, 1]` meets the strategy hypotheses of the uniqueness
  clause (entries in `(0, 1)`); the condition on `q` is separate.
* With `q = (1, 1, 1; 0, 0, 0)` both states are absorbing, and with uniformly random play the
  matrix has two different stationary distributions, so the excluded transition vector cannot be
  allowed.
* With `q = 0` the second state is absorbing alone, and with uniformly random play the stationary
  distribution is still unique: the uniform distribution on the outcomes of `s₂`.
* With `q = (0, 0, 0; 1, 1, 1)` the state alternates. From `(s₁, C, C)`, with uniformly random
  play, `b₁ = 2` and `b₂ = c = 1`, the expected payoff of round `0` is `b₁ - c = 1` and that of
  round `t ≥ 1` alternates between `0` and `1/2`, so it has no limit, while its Cesàro means tend
  to the payoff `1/4` of the unique stationary distribution: the long-run payoff needs the Cesàro
  reading. The Cesàro means of the cooperation rates tend to `1/2`.
* For `δ = 0`, `discountedVector 0 v₀ q p p' = v₀` for all real vectors, and for `0 ≤ δ < 1` and
  `q`, `p`, `p'` with entries in `[0, 1]`, the discounted vector from a point mass at an outcome is
  the discounted state visitation `visitation` of CSLibExt's Markov reward processes.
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

/- Player 1's payoff in each outcome `(s_i, a, ã)`: `b_i` when the co-player cooperates
(`ã = C`), minus `c` when player 1 cooperates (`a = C`). -/
example (b₁ b₂ c : ℝ) (ω : Fin 8) :
    payoff b₁ b₂ c (Pi.single ω 1) = ![b₁ - c, -c, b₁, 0, b₂ - c, -c, b₂, 0] ω := by
  fin_cases ω <;> simp [payoff]

/- The cooperation rate of each outcome `(s_i, a, ã)` is the fraction of the two players who
cooperate in it: `1` for `CC`, `1/2` for `CD` and `DC`, `0` for `DD`, in both states. -/
example (ω : Fin 8) :
    cooperationRate (Pi.single ω 1) = ![1, 1 / 2, 1 / 2, 0, 1, 1 / 2, 1 / 2, 0] ω := by
  fin_cases ω <;> simp [cooperationRate]

/- With error rate `1/10`, a deterministic strategy on the eight outcomes has entries `1/10` and
`9/10`. -/
example : Domains.Biology.Ecology.AlternatingDonationGame.withErrors (1 / 10)
      (![1, 0, 0, 0, 1, 0, 0, 1] : Fin 8 → ℝ) =
    ![9 / 10, 1 / 10, 1 / 10, 1 / 10, 9 / 10, 1 / 10, 1 / 10, 9 / 10] := by
  ext k
  fin_cases k <;> norm_num [Domains.Biology.Ecology.AlternatingDonationGame.withErrors]

/- Strategies with entries in `[0, 1]` played with error rate `1/10` have every entry in `(0, 1)`,
as the uniqueness clause of `stationary_and_discounted_payoffs` asks. -/
example (p₀ : Fin 8 → ℝ) (hp₀ : ∀ k, p₀ k ∈ Icc (0 : ℝ) 1) (k : Fin 8) :
    Domains.Biology.Ecology.AlternatingDonationGame.withErrors (1 / 10) p₀ k ∈ Ioo (0 : ℝ) 1 :=
  Domains.Biology.Ecology.AlternatingDonationGame.withErrors_mem_Ioo (by norm_num) (by norm_num)
    hp₀ k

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

/- With `q = 0` only the second state is absorbing; with uniformly random play the stationary
distribution is still unique. -/
example : ∃! v : StochasticMatrix.Distribution 7,
    (stochasticMatrix tsgZero_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary v := by
  have h := (stationary_and_discounted_payoffs 2 1 1 tsgZero_mem_Icc tsgHalf_mem_Icc
    tsgHalf_mem_Icc).2.1 tsgHalf_mem_Ioo tsgHalf_mem_Ioo (by
      intro h
      have := congrFun h 0
      norm_num at this)
  exact h.1

/- It is the uniform distribution on the outcomes of `s₂`. -/
example : (stochasticMatrix tsgZero_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary
    ⟨![0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4], by intro i; fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_eight]; norm_num⟩ := by
  intro j
  fin_cases j <;>
    norm_num [stochasticMatrix, transitionMatrix, tsgHalf, Fin.sum_univ_succ]

/-! ### A periodic environment: the state alternates -/

private noncomputable def tsgAlt : Fin 6 → ℝ := ![0, 0, 0, 1, 1, 1]

private theorem tsgAlt_mem_Icc (k : Fin 6) : tsgAlt k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> norm_num [tsgAlt]

private theorem tsgAlt_ne : tsgAlt ≠ ![1, 1, 1, 0, 0, 0] := by
  intro h
  have := congrFun h 0
  norm_num [tsgAlt] at this

-- Uniform actions in `s₁`, uniform actions in `s₂`, and the uniform distribution on the outcomes.
private noncomputable def tsgOnOne : Fin 8 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 0, 0, 0]

private noncomputable def tsgOnTwo : Fin 8 → ℝ := ![0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4]

private noncomputable def tsgUniform : Fin 8 → ℝ := fun _ => 1 / 8

private theorem tsgOnOne_mul :
    tsgOnOne ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf = tsgOnTwo := by
  ext j
  fin_cases j <;>
    norm_num [vecMul, dotProduct, Fin.sum_univ_eight, transitionMatrix, tsgOnOne, tsgOnTwo,
      tsgAlt, tsgHalf]

private theorem tsgOnTwo_mul :
    tsgOnTwo ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf = tsgOnOne := by
  ext j
  fin_cases j <;>
    norm_num [vecMul, dotProduct, Fin.sum_univ_eight, transitionMatrix, tsgOnOne, tsgOnTwo,
      tsgAlt, tsgHalf]

private theorem tsgStart_mul :
    Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf = tsgOnTwo := by
  ext j
  fin_cases j <;> norm_num [transitionMatrix, tsgOnTwo, tsgAlt, tsgHalf]

/- From `(s₁, C, C)`, the outcome of round `2 n + 1` is uniform on `s₂` and that of round
`2 n + 2` uniform on `s₁`. -/
private theorem tsgPeriodic (n : ℕ) :
    Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ (2 * n + 1) =
        tsgOnTwo ∧
      Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ (2 * n + 2) =
        tsgOnOne := by
  induction n with
  | zero =>
    have h1 : Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ 1 =
        tsgOnTwo := by
      rw [pow_one, tsgStart_mul]
    refine ⟨h1, ?_⟩
    rw [show 2 * 0 + 2 = 1 + 1 from rfl, pow_succ, ← vecMul_vecMul, h1, tsgOnTwo_mul]
  | succ n ih =>
    have h1 : Pi.single (0 : Fin 8) (1 : ℝ) ᵥ*
        transitionMatrix tsgAlt tsgHalf tsgHalf ^ (2 * (n + 1) + 1) = tsgOnTwo := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, pow_succ, ← vecMul_vecMul, ih.2,
        tsgOnOne_mul]
    refine ⟨h1, ?_⟩
    rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by ring, pow_succ, ← vecMul_vecMul, h1,
      tsgOnTwo_mul]

/- With uniformly random play, `b₁ = 2` and `b₂ = c = 1`, the expected payoff of round `0` from
`(s₁, C, C)` is that of `(s₁, C, C)` itself, `b₁ - c = 1`. -/
example : payoff 2 1 1
    (Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ 0) = 1 := by
  norm_num [payoff]

/- With uniformly random play, `b₁ = 2` and `b₂ = c = 1`, the expected payoff of round `t ≥ 1`
from `(s₁, C, C)` is `0` in the odd rounds and `1/2` in the even rounds, so it has no limit. -/
example : ¬ ∃ L, Tendsto (fun t : ℕ => payoff 2 1 1
    (Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ t)) atTop
    (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hodd : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    refine (hL.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)).congr
      fun n => ?_
    simp only [Function.comp_apply, (tsgPeriodic n).1]
    norm_num [payoff, tsgOnTwo]
  have heven : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 L) := by
    refine (hL.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 2)) tendsto_id)).congr
      fun n => ?_
    simp only [Function.comp_apply, (tsgPeriodic n).2]
    norm_num [payoff, tsgOnOne]
  have h0 := tendsto_const_nhds_iff.1 hodd
  have h12 := tendsto_const_nhds_iff.1 heven
  norm_num [← h0] at h12

-- The uniform distribution on the eight outcomes is stationary.
private theorem tsgUniform_isStationary :
    (stochasticMatrix tsgAlt_mem_Icc tsgHalf_mem_Icc tsgHalf_mem_Icc).IsStationary
      ⟨tsgUniform, fun i => by norm_num [tsgUniform],
        by norm_num [tsgUniform, Fin.sum_univ_eight]⟩ := by
  intro j
  fin_cases j <;>
    norm_num [stochasticMatrix, transitionMatrix, tsgAlt, tsgHalf, tsgUniform, Fin.sum_univ_succ]

/- The Cesàro means of these expected payoffs converge, by the long-run clause of
`stationary_and_discounted_payoffs`, to the payoff `1/4` of the unique stationary distribution,
the uniform distribution on the eight outcomes. -/
example : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, payoff 2 1 1
    (Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ t)) atTop
    (𝓝 (1 / 4)) := by
  have h := (((stationary_and_discounted_payoffs 2 1 1 tsgAlt_mem_Icc tsgHalf_mem_Icc
    tsgHalf_mem_Icc).2.1 tsgHalf_mem_Ioo tsgHalf_mem_Ioo tsgAlt_ne).2 _ tsgUniform_isStationary
    (Pi.single 0 1) (by simp)).1
  have h' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, payoff 2 1 1
      (Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ t)) atTop
      (𝓝 (payoff 2 1 1 tsgUniform)) := h
  have h14 : payoff 2 1 1 tsgUniform = 1 / 4 := by norm_num [payoff, tsgUniform]
  rwa [h14] at h'

/- The cooperation rate of the uniform distribution on the outcomes is `1/2`, as each player
cooperates with probability `1/2`. -/
example : cooperationRate tsgUniform = 1 / 2 := by
  norm_num [cooperationRate, tsgUniform]

/- The Cesàro means of the expected cooperation rates from `(s₁, C, C)` converge, by the long-run
clause of `stationary_and_discounted_payoffs`, to `1/2`, the cooperation rate of the unique
stationary distribution. -/
example : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, cooperationRate
    (Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ t)) atTop
    (𝓝 (1 / 2)) := by
  have h := (((stationary_and_discounted_payoffs 2 1 1 tsgAlt_mem_Icc tsgHalf_mem_Icc
    tsgHalf_mem_Icc).2.1 tsgHalf_mem_Ioo tsgHalf_mem_Ioo tsgAlt_ne).2 _ tsgUniform_isStationary
    (Pi.single 0 1) (by simp)).2
  have h' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, cooperationRate
      (Pi.single (0 : Fin 8) (1 : ℝ) ᵥ* transitionMatrix tsgAlt tsgHalf tsgHalf ^ t)) atTop
      (𝓝 (cooperationRate tsgUniform)) := h
  have h12 : cooperationRate tsgUniform = 1 / 2 := by norm_num [cooperationRate, tsgUniform]
  rwa [h12] at h'

/- For `δ = 0` the discounted vector is the first round's vector `v₀`, for all real vectors. -/
example (v₀ : Fin 8 → ℝ) (q : Fin 6 → ℝ) (p p' : Fin 8 → ℝ) :
    discountedVector 0 v₀ q p p' = v₀ := by
  simp [discountedVector]

/- For `0 ≤ δ < 1` and `q`, `p`, `p'` with entries in `[0, 1]`, the discounted vector from a point
mass at the outcome `ω₀` is the discounted state visitation `(1 - δ) ∑ₜ δᵗ (M ^ t) ω₀ ω` of
CSLibExt's Markov reward processes. -/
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
example (p p' : Fin 8 → ℝ) (ω ω' : Fin 4) (ω₀ : Fin 8) :
    transitionMatrix (fun _ => 1) p p' (Fin.castAdd 4 ω) (Fin.castAdd 4 ω') =
        markovMatrix (fun k => p (Fin.castAdd 4 k)) (fun k => p' (Fin.castAdd 4 k)) ω ω' ∧
      transitionMatrix (fun _ => 1) p p' ω₀ (Fin.natAdd 4 ω') = 0 := by
  refine ⟨?_, ?_⟩
  · fin_cases ω <;> fin_cases ω' <;> simp [transitionMatrix, markovMatrix, yView]
  · fin_cases ω₀ <;> fin_cases ω' <;> simp [transitionMatrix]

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
