/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import CSLibExt.Algorithms.Lean.MDP.SimulationLemma

/-!
# The simulation lemma for action values

Two finite MDPs `M` and `M̂` on the same states and actions, with the same rewards but different
transition probabilities, give a stationary stochastic policy `π` two action-value functions
`Q^π` and `Q̂^π` (`stochQValue`). For a discount `0 ≤ γ < 1`, view action values as vectors
indexed by state-action pairs and let `P^π((s, a), (s', a')) = P(s' | s, a) π(a' | s')` be the
matrix on state-action pairs (`stateActionKernel`). This file proves:

* `stochQValue_sub_stochQValue_eq`: **the simulation lemma** in the form of Agarwal, Brantley,
  Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, Lemma 2.2:
  `Q^π - Q̂^π = γ (I - γ P̂^π)⁻¹ (P - P̂) V^π`, where `(I - γ P̂^π)⁻¹ c` is the value `mrpValue` of
  the reward `c` in the Markov chain on state-action pairs with transition matrix `P̂^π`.
* `abs_stochQValue_sub_stochQValue_le`: with rewards in `[0, 1]` and transition rows within `ε`
  in `ℓ¹`, `|Q^π(s, a) - Q̂^π(s, a)| ≤ γ ε / (1 - γ)²` (the uniform value accuracy step in the
  proof of AJKS Proposition 2.1).

The state-value form is in `SimulationLemma`. Source: AJKS, June 27, 2026 draft, Section 1.1.2
(the matrix `P^π`), Lemmas 2.2 and 2.3 and the proof of Proposition 2.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- The matrix with entries `P^π((s, a), (s', a')) = P(s' | s, a) π(a' | s')` on state-action
pairs induced by the stationary stochastic policy `π` (AJKS Section 1.1.2). When
`M.Stochastic` holds, `stateActionKernel_mem` proves it is the transition matrix for the induced
chain. -/
def stateActionKernel (M : MDP S A ℝ) (π : StochasticPolicy S A) : Matrix (S × A) (S × A) ℝ :=
  fun p q => M.prob p.1 p.2 q.1 * π.prob q.1 q.2

/-- A stochastic policy on a stochastic MDP induces a row-stochastic matrix on state-action
pairs. -/
theorem stateActionKernel_mem [DecidableEq A] {M : MDP S A ℝ} (hM : M.Stochastic)
    (π : StochasticPolicy S A) : stateActionKernel M π ∈ rowStochastic ℝ (S × A) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun p q => mul_nonneg (hM.1 _ _ _) (π.prob_nonneg _ _), fun p => ?_⟩
  simp only [stateActionKernel, Fintype.sum_prod_type, ← Finset.mul_sum,
    StochasticPolicy.sum_prob, mul_one]
  exact hM.2 _ _

variable {M M' : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1)

private theorem gensim_a_kernel_sum {M M' : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A) (s : S)
    (a : A) :
    ∑ q, stateActionKernel M' π (s, a) q *
        (stochQValue hM hγ0 hγ1 π q.1 q.2 - stochQValue hM' hγ0 hγ1 π q.1 q.2) =
      ∑ s', M'.prob s a s' *
        (stochValue M γ hM hγ0 hγ1 π s' - stochValue M' γ hM' hγ0 hγ1 π s') := by
  simp only [stateActionKernel, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  have hterm : ∀ a' : A, (M'.prob s a s' * π.prob s' a') *
      (stochQValue hM hγ0 hγ1 π s' a' - stochQValue hM' hγ0 hγ1 π s' a') =
      M'.prob s a s' *
        (π.prob s' a' *
          (stochQValue hM hγ0 hγ1 π s' a' - stochQValue hM' hγ0 hγ1 π s' a')) :=
    fun a' => by ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsplit : ∀ a' : A, π.prob s' a' *
      (stochQValue hM hγ0 hγ1 π s' a' - stochQValue hM' hγ0 hγ1 π s' a') =
      π.prob s' a' * stochQValue hM hγ0 hγ1 π s' a' -
        π.prob s' a' * stochQValue hM' hγ0 hγ1 π s' a' := fun a' => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, stochQValue]
  rw [← stochValue_eq hM hγ0 hγ1 π s', ← stochValue_eq hM' hγ0 hγ1 π s']

/-- **The simulation lemma** (AJKS Lemma 2.2): if the MDPs `M` and `M'` have the same rewards,
then for every stationary stochastic policy `π`, as vectors on state-action pairs,
`Q^π_M - Q^π_{M'} = γ (I - γ P^π_{M'})⁻¹ (P_M - P_{M'}) V^π_M`. -/
theorem stochQValue_sub_stochQValue_eq [DecidableEq A] (hr : M.reward = M'.reward)
    (π : StochasticPolicy S A) :
    Function.uncurry (stochQValue hM hγ0 hγ1 π) - Function.uncurry (stochQValue hM' hγ0 hγ1 π) =
      γ • mrpValue (stateActionKernel M' π) (stateActionKernel_mem hM' π) hγ0 hγ1 (fun p =>
        ∑ s', (M.prob p.1 p.2 s' - M'.prob p.1 p.2 s') * stochValue M γ hM hγ0 hγ1 π s') := by
  rw [← mrpValue_smul]
  refine eq_mrpValue (stateActionKernel_mem hM' π) hγ0 hγ1 ?_
  intro p
  obtain ⟨s, a⟩ := p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_def]
  rw [gensim_a_kernel_sum hM hM' hγ0 hγ1 π s a]
  simp only [stochQValue, qValue]
  have hrw : M.reward s a = M'.reward s a := by rw [hr]
  rw [hrw]
  have hC : ∀ s', (M.prob s a s' - M'.prob s a s') *
      stochValue M γ hM hγ0 hγ1 π s' =
      M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s' -
        M'.prob s a s' * stochValue M γ hM hγ0 hγ1 π s' := fun s' => by ring
  have hD : ∀ s', M'.prob s a s' *
      (stochValue M γ hM hγ0 hγ1 π s' - stochValue M' γ hM' hγ0 hγ1 π s') =
      M'.prob s a s' * stochValue M γ hM hγ0 hγ1 π s' -
        M'.prob s a s' * stochValue M' γ hM' hγ0 hγ1 π s' := fun s' => by ring
  simp_rw [hC, hD, Finset.sum_sub_distrib]
  ring

/-- **Model accuracy gives action-value accuracy** (AJKS Lemmas 2.2 and 2.3, as in the proof of
Proposition 2.1): if `M` and `M'` have the same rewards, all in `[0, 1]`, and
`∑ s', |P(s, a, s') - P'(s, a, s')| ≤ ε` for all `s, a`, then for every stationary stochastic
policy `π`, state `s` and action `a`, `|Q^π_M(s, a) - Q^π_{M'}(s, a)| ≤ γ ε / (1 - γ)²`. -/
theorem abs_stochQValue_sub_stochQValue_le (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {ε : ℝ}
    (hε : ∀ s a, ∑ s', |M.prob s a s' - M'.prob s a s'| ≤ ε) (π : StochasticPolicy S A) (s : S)
    (a : A) :
    |stochQValue hM hγ0 hγ1 π s a - stochQValue hM' hγ0 hγ1 π s a| ≤ γ * ε / (1 - γ) ^ 2 := by
  have hrw : M.reward s a = M'.reward s a := by rw [hr]
  have hr01' : ∀ s a, 0 ≤ M'.reward s a ∧ M'.reward s a ≤ 1 := by
    rw [← hr]
    exact hr01
  have h1γ : 0 < 1 - γ := by linarith
  have hC : 0 ≤ 1 / (1 - γ) := le_of_lt (one_div_pos.mpr h1γ)
  have h1γne : (1 : ℝ) - γ ≠ 0 := ne_of_gt h1γ
  have hV : ∀ s', |stochValue M γ hM hγ0 hγ1 π s' -
      stochValue M' γ hM' hγ0 hγ1 π s'| ≤ γ * ε / (1 - γ) ^ 2 := by
    intro s'
    exact abs_stochValue_sub_stochValue_le hM hM' hγ0 hγ1 hr hr01 hε π s'
  have hV' : ∀ s', |stochValue M' γ hM' hγ0 hγ1 π s'| ≤ 1 / (1 - γ) := by
    intro s'
    have hm := stochValue_mem_Icc hM' hγ0 hγ1 hr01' π s'
    rw [Set.mem_Icc] at hm
    obtain ⟨h0, h1⟩ := hm
    rw [abs_of_nonneg h0]
    exact h1
  unfold stochQValue qValue
  rw [hrw]
  have hdiff : ∀ (r X Y : ℝ), (r + γ * X) - (r + γ * Y) = γ * (X - Y) := by
    intro r X Y
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ0]
  have hdecomp : (∑ s', M.prob s a s' * stochValue M γ hM hγ0 hγ1 π s') -
      (∑ s', M'.prob s a s' * stochValue M' γ hM' hγ0 hγ1 π s') =
      (∑ s', M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
        stochValue M' γ hM' hγ0 hγ1 π s')) +
        (∑ s', (M.prob s a s' - M'.prob s a s') *
          stochValue M' γ hM' hγ0 hγ1 π s') := by
    have hfg : ∀ (p p' v v' : ℝ), p * (v - v') + (p - p') * v' =
        p * v - p' * v' := by
      intro p p' v v'
      ring
    rw [← Finset.sum_add_distrib]
    simp_rw [hfg]
    rw [Finset.sum_sub_distrib]
  rw [hdecomp]
  have htri : |∑ s', M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
      stochValue M' γ hM' hγ0 hγ1 π s') +
      ∑ s', (M.prob s a s' - M'.prob s a s') *
        stochValue M' γ hM' hγ0 hγ1 π s'| ≤
      (∑ s', |M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
        stochValue M' γ hM' hγ0 hγ1 π s')|) +
        (∑ s', |(M.prob s a s' - M'.prob s a s') *
          stochValue M' γ hM' hγ0 hγ1 π s'|) :=
    le_trans (abs_add_le _ _)
      (add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (Finset.abs_sum_le_sum_abs _ _))
  have hsum1 : ∑ s', |M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
      stochValue M' γ hM' hγ0 hγ1 π s')| ≤ γ * ε / (1 - γ) ^ 2 := by
    calc ∑ s', |M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
          stochValue M' γ hM' hγ0 hγ1 π s')|
        = ∑ s', M.prob s a s' * |stochValue M γ hM hγ0 hγ1 π s' -
            stochValue M' γ hM' hγ0 hγ1 π s'| := by
          apply Finset.sum_congr rfl
          intro s' _
          rw [abs_mul, abs_of_nonneg (hM.1 s a s')]
      _ ≤ ∑ s', M.prob s a s' * (γ * ε / (1 - γ) ^ 2) := by
          apply Finset.sum_le_sum
          intro s' _
          exact mul_le_mul_of_nonneg_left (hV s') (hM.1 s a s')
      _ = γ * ε / (1 - γ) ^ 2 := by
          rw [← Finset.sum_mul, hM.2 s a, one_mul]
  have hsum2 : ∑ s', |(M.prob s a s' - M'.prob s a s') *
      stochValue M' γ hM' hγ0 hγ1 π s'| ≤ ε * (1 / (1 - γ)) := by
    calc ∑ s', |(M.prob s a s' - M'.prob s a s') *
          stochValue M' γ hM' hγ0 hγ1 π s'|
        = ∑ s', |M.prob s a s' - M'.prob s a s'| *
            |stochValue M' γ hM' hγ0 hγ1 π s'| := by
          apply Finset.sum_congr rfl
          intro s' _
          rw [abs_mul]
      _ ≤ ∑ s', |M.prob s a s' - M'.prob s a s'| * (1 / (1 - γ)) := by
          apply Finset.sum_le_sum
          intro s' _
          exact mul_le_mul_of_nonneg_left (hV' s') (abs_nonneg _)
      _ = (∑ s', |M.prob s a s' - M'.prob s a s'|) * (1 / (1 - γ)) := by
          rw [Finset.sum_mul]
      _ ≤ ε * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_right (hε s a) hC
  have hXY : |∑ s', M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
      stochValue M' γ hM' hγ0 hγ1 π s') +
      ∑ s', (M.prob s a s' - M'.prob s a s') *
        stochValue M' γ hM' hγ0 hγ1 π s'| ≤
      γ * ε / (1 - γ) ^ 2 + ε * (1 / (1 - γ)) :=
    le_trans htri (add_le_add hsum1 hsum2)
  calc γ * |∑ s', M.prob s a s' * (stochValue M γ hM hγ0 hγ1 π s' -
        stochValue M' γ hM' hγ0 hγ1 π s') +
        ∑ s', (M.prob s a s' - M'.prob s a s') *
          stochValue M' γ hM' hγ0 hγ1 π s'|
      ≤ γ * (γ * ε / (1 - γ) ^ 2 + ε * (1 / (1 - γ))) :=
        mul_le_mul_of_nonneg_left hXY hγ0
    _ = γ * ε / (1 - γ) ^ 2 := by
        field_simp
        ring

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
