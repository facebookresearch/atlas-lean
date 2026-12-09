/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GenerativeModel

import Mathlib.Algebra.Order.GroupWithZero.Finset

/-!
# Generative-model sample bound with bounded rewards

The sampling theorem gives simultaneous transition-row accuracy and optimal action-value
accuracy, together with bounds on original and empirical optimal state values. Private helpers
bound the optimal state values of a stochastic MDP with rewards in `[0, Rmax]` by
`[0, Rmax/(1-γ)]`, and transfer optimal state and action values between two MDPs with the same
transitions whose rewards differ by a nonnegative factor.

Source: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
and Algorithms* (27 June 2026), §2.1, Lemmas 2.2–2.3 and Proposition 2.1.
https://rltheorybook.github.io/rltheorybook_ABJKS.pdf
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

universe u v w

private theorem optimalValue_mem_Icc {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (γ Rmax : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ Rmax) (s : S) :
    optimalValue M γ hM hγ₀ hγ₁ s ∈ Set.Icc 0 (Rmax / (1 - γ)) := by
  classical
  let π := StochasticPolicy.ofDet (greedy M γ (optimalValue M γ hM hγ₀ hγ₁))
  have hv : stochValue M γ hM hγ₀ hγ₁ π = optimalValue M γ hM hγ₀ hγ₁ :=
    (stochValue_ofDet hM hγ₀ hγ₁ _).trans (policyValue_greedy hM hγ₀ hγ₁)
  have hr₀ : 0 ≤ policyReward M π := fun y =>
    Finset.sum_nonneg fun a _ => mul_nonneg (π.prob_nonneg y a) (hr y a).1
  have hr₁ : policyReward M π ≤ fun _ => Rmax := fun y => by
    calc
      policyReward M π y ≤ ∑ a, π.prob y a * Rmax :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hr y a).2 (π.prob_nonneg y a)
      _ = Rmax := by rw [← Finset.sum_mul, π.sum_prob, one_mul]
  rw [← hv]
  refine ⟨mrpValue_nonneg (policyKernel_mem hM π) hγ₀ hγ₁ hr₀ s, ?_⟩
  have h := mrpValue_mono (policyKernel_mem hM π) hγ₀ hγ₁ hr₁ s
  rwa [mrpValue_const] at h

private theorem optimalValue_and_qValue_scale {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] [Nonempty A]
    (M N : MDP S A ℝ) (hM : M.Stochastic) (hN : N.Stochastic)
    (γ k : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hk : 0 ≤ k)
    (hr : ∀ s a, M.reward s a = k * N.reward s a) (hp : M.prob = N.prob) :
    (optimalValue M γ hM hγ₀ hγ₁ = fun s => k * optimalValue N γ hN hγ₀ hγ₁ s) ∧
      ∀ s a, qValue M γ (optimalValue M γ hM hγ₀ hγ₁) s a =
        k * qValue N γ (optimalValue N γ hN hγ₀ hγ₁) s a := by
  have hq (V : S → ℝ) (s : S) (a : A) :
      qValue M γ (fun y => k * V y) s a = k * qValue N γ V s a := by
    simp only [qValue, hr, hp]
    simp_rw [mul_left_comm (N.prob s a _) k]
    rw [← Finset.mul_sum]
    ring
  have hv : optimalValue M γ hM hγ₀ hγ₁ =
      fun s => k * optimalValue N γ hN hγ₀ hγ₁ s := by
    symm
    apply eq_optimalValue_of_bellman_eq hM hγ₀ hγ₁
    funext s
    simp only [bellman, hq]
    rw [← Finset.mul₀_sup' hk]
    exact congrArg (fun x => k * x) (congrFun (bellman_optimalValue hN hγ₀ hγ₁) s)
  exact ⟨hv, fun s a => by rw [hv]; exact hq _ s a⟩

/-- **Generative-model sample bound (restricted, non-minimax).** There is a universal
constant `c > 0` such that `n ≥ c (|S| + log (|S||A|/δ)) / η²` independent next-state samples
per row give simultaneous empirical transition-row `L¹` error at most `η` with probability
at least `1 - δ`, for `0 < η ≤ 2` and `0 < δ < 1`. On every such accurate outcome, the optimal
action-value error is at most `Rmax γη/(1-γ)²` for rewards in `[0,Rmax]` and `0 ≤ γ < 1`.
The original and empirical optimal state values lie in `[0,Rmax/(1-γ)]`. Taking `Rmax = 1`
gives the normalized-reward statement. States and actions are finite and nonempty; samples
are measurable and independent within each row, with the true next-state marginal law.

Source: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
and Algorithms* (27 June 2026), §2.1, Lemmas 2.2–2.3 and Proposition 2.1.
https://rltheorybook.github.io/rltheorybook_ABJKS.pdf
For rewards in $[0,1]$, $0<\epsilon<1/(1-\gamma)$ and $0<\delta<1$, Proposition 2.1 assumes at least
$c|S|\log(c|S||A|/\delta)/((1-\gamma)^4\epsilon^2)$ samples per pair. It does not state the additive
threshold or the arbitrary reward scale here. The normalized probability bound is proved by
`measureReal_empiricalMDP_accurate`. -/
public theorem generativeModelSampleBound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Type u} {A : Type v} {Ω : Type w}
        [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
        [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (M : MDP S A ℝ) (hM : M.Stochastic) (n : ℕ) (hn : 0 < n)
        (X : S → A → Fin n → Ω → S)
        (hX : ∀ s a i, Measurable (X s a i))
        (hI : ∀ s a, iIndepFun (X s a) μ)
        (hp : ∀ s a i y, μ.real (X s a i ⁻¹' {y}) = M.prob s a y)
        (γ η δ Rmax : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
        (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ Rmax)
        (hη : 0 < η) (hη₂ : η ≤ 2) (hδ : 0 < δ) (hδ₁ : δ < 1)
        (hsize : c * ((Fintype.card S : ℝ) +
          Real.log ((Fintype.card S : ℝ) * Fintype.card A / δ)) / η ^ 2 ≤ (n : ℝ)),
        let M' := fun ω => empiricalMDP M (fun s a i => X s a i ω)
        let hM' := fun ω => empiricalMDP_stochastic M (fun s a i => X s a i ω) hn
        let G : Set Ω := {ω | ∀ s a, ∑ y, |(M' ω).prob s a y - M.prob s a y| ≤ η}
        1 - δ ≤ μ.real G ∧
          (∀ ω, ω ∈ G → ∀ s a,
            |qValue (M' ω) γ (optimalValue (M' ω) γ (hM' ω) hγ₀ hγ₁) s a -
              qValue M γ (optimalValue M γ hM hγ₀ hγ₁) s a| ≤
                Rmax * γ * η / (1 - γ) ^ 2) ∧
          ∀ ω s,
            optimalValue M γ hM hγ₀ hγ₁ s ∈ Set.Icc 0 (Rmax / (1 - γ)) ∧
            optimalValue (M' ω) γ (hM' ω) hγ₀ hγ₁ s ∈ Set.Icc 0 (Rmax / (1 - γ))
    := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro S A Ω _ _ _ _ _ _ _ _ μ _ M hM n hn X hX hI hp γ η δ Rmax hγ₀ hγ₁ hr
    hη _hη₂ hδ _hδ₁ hsize
  dsimp only
  have hR : 0 ≤ Rmax :=
    (hr (Classical.arbitrary S) (Classical.arbitrary A)).1.trans
      (hr (Classical.arbitrary S) (Classical.arbitrary A)).2
  let N : MDP S A ℝ := ⟨fun s a => M.reward s a / Rmax, M.prob⟩
  have hN : N.Stochastic := hM
  have hrN : ∀ s a, 0 ≤ N.reward s a ∧ N.reward s a ≤ 1 := by
    intro s a
    refine ⟨div_nonneg (hr s a).1 hR, ?_⟩
    by_cases hzero : Rmax = 0
    · simp [N, hzero]
    · exact (div_le_one (lt_of_le_of_ne hR (Ne.symm hzero))).mpr (hr s a).2
  have hscale : ∀ s a, M.reward s a = Rmax * N.reward s a := by
    intro s a
    by_cases hzero : Rmax = 0
    · have hz : M.reward s a = 0 := le_antisymm (hzero ▸ (hr s a).2) (hr s a).1
      simp [N, hzero, hz]
    · dsimp [N]
      field_simp
  have hprob := measureReal_empiricalMDP_accurate N hN X hX hI hp hn hγ₀ hγ₁ hrN hη hδ hsize
  refine ⟨hprob.trans (measureReal_mono fun ω hω => hω.1), ?_, ?_⟩
  · intro ω hω s a
    let x := fun s a i => X s a i ω
    have hM' := empiricalMDP_stochastic M x hn
    have hN' := empiricalMDP_stochastic N x hn
    have hrow : ∀ s a, ∑ y, |N.prob s a y - (empiricalMDP N x).prob s a y| ≤ η := by
      intro s a
      simpa only [N, x, empiricalMDP, abs_sub_comm] using hω s a
    have he := abs_optimalQ_sub_optimalQ_le hN hN' hγ₀ hγ₁ rfl hrN hrow s a
    rw [abs_sub_comm] at he
    have hm := (optimalValue_and_qValue_scale M N hM hN γ Rmax hγ₀ hγ₁ hR hscale rfl).2 s a
    have hm' := (optimalValue_and_qValue_scale (empiricalMDP M x) (empiricalMDP N x)
      hM' hN' γ Rmax hγ₀ hγ₁ hR hscale rfl).2 s a
    rw [hm', hm, ← mul_sub, abs_mul, abs_of_nonneg hR]
    calc
      Rmax * |qValue (empiricalMDP N x) γ (optimalValue (empiricalMDP N x) γ hN' hγ₀ hγ₁) s a -
          qValue N γ (optimalValue N γ hN hγ₀ hγ₁) s a| ≤
          Rmax * (γ * η / (1 - γ) ^ 2) := mul_le_mul_of_nonneg_left he hR
      _ = Rmax * γ * η / (1 - γ) ^ 2 := by ring
  · intro ω s
    exact ⟨optimalValue_mem_Icc M hM γ Rmax hγ₀ hγ₁ hr s,
      optimalValue_mem_Icc _ (empiricalMDP_stochastic M _ hn) γ Rmax hγ₀ hγ₁ hr s⟩

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

end
