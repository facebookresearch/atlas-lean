/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ReturnMixingTime

/-!
# Tests for the ε-return mixing time

* The two-state chain of Kearns and Singh's Figure 1, with `Δ = 1/2` and `R = 1`: from the
  payoff-`0` state the chain moves to an absorbing payoff-`1` state with probability `1/2` per
  step. Its only policy is ergodic, with stationary distribution `(0, 1)`; its asymptotic return
  is `1`; its `2`-step return from the payoff-`0` state is `1/4`; and its `1/2`-return mixing time
  is finite.
* Two absorbing states with payoffs `0` and `1`: the only policy is not ergodic, the two states
  give the different limits `0` and `1`, so the asymptotic return is `0` by convention, and the
  class `Π^{T,ε}_M` is empty.
* One state with payoff `2`: the `T`-step return is `2` for `T ≥ 1` but `0` for `T = 0`, the
  asymptotic return is `2`, the `ε`-return mixing time is `1` for `ε ≥ 0` and `⊤` for `ε < 0`, and
  `opt(Π^{1,0}_M) = 2`.
* The `T`-step return agrees with the `T`-step return of the history-dependent policy that plays
  the stationary policy, divided by `T`.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.ReturnMixingTimeTests

open Cslib.Algorithms.Lean.MarkovDecision MDP Filter Topology

/-! ### Kearns and Singh's Figure 1 -/

-- The chain of Figure 1 with `Δ = 1/2` and `R = 1`: state `0` pays `0`, stays with probability
-- `1/2` and moves to state `1` with probability `1/2`; state `1` pays `1` and is absorbing.
private noncomputable def figure1 : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 1 then 1 else 0
  prob s _ s' := if s = 0 then (1 / 2 : ℝ) else if s' = 1 then 1 else 0

private theorem figure1_stochastic : figure1.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases s' <;> norm_num [figure1]
  · fin_cases s <;> norm_num [figure1, Fin.sum_univ_two]

-- The stationary distribution `(0, 1)`.
private noncomputable def figure1Stationary : Fin 2 → ℝ := fun s => if s = 1 then 1 else 0

private theorem figure1Stationary_spec :
    (∀ s, 0 ≤ figure1Stationary s) ∧ ∑ s, figure1Stationary s = 1 ∧
      ∀ s', ∑ s, figure1Stationary s * figure1.prob s () s' = figure1Stationary s' := by
  refine ⟨fun s => ?_, ?_, fun s' => ?_⟩
  · fin_cases s <;> norm_num [figure1Stationary]
  · norm_num [figure1Stationary, Fin.sum_univ_two]
  · fin_cases s' <;> norm_num [figure1Stationary, figure1, Fin.sum_univ_two]

-- The only policy is ergodic: a stationary distribution `d` has `d 0 = d 0 / 2`, so `d = (0, 1)`.
private theorem figure1_isErgodic : figure1.IsErgodic fun _ => () := by
  refine ⟨figure1Stationary, figure1Stationary_spec, fun d ⟨_, hsum, hstat⟩ => ?_⟩
  have h0 := hstat 0
  norm_num [figure1, Fin.sum_univ_two] at h0 hsum
  have hd0 : d 0 = 0 := by linarith
  have hd1 : d 1 = 1 := by linarith
  funext s
  fin_cases s <;> simp [figure1Stationary, hd0, hd1]

example : figure1.asymptoticReturn (fun _ => ()) = 1 := by
  rw [(tendsto_tStepReturn_asymptoticReturn figure1_stochastic figure1_isErgodic
    figure1Stationary_spec).2]
  norm_num [figure1Stationary, figure1, Fin.sum_univ_two]

-- From the payoff-`0` state, the `2`-step return is `(0 + 1/2) / 2 = 1/4`.
example : figure1.tStepReturn (fun _ => ()) 0 2 = 1 / 4 := by
  rw [tStepReturn_eq_inv_mul_sum figure1_stochastic]
  simp [Finset.sum_range_succ, Matrix.mulVec, dotProduct, figure1, transitionMatrix]
  norm_num

example : ∃ T : ℕ, figure1.returnMixingTime (fun _ => ()) (1 / 2) = T ∧ 1 ≤ T := by
  obtain ⟨T, hT, hT1, -⟩ :=
    exists_returnMixingTime_eq figure1_stochastic figure1_isErgodic (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨T, hT, hT1⟩

/-! ### Two absorbing states with different payoffs -/

-- Two absorbing states: state `0` pays `0`, state `1` pays `1`.
private noncomputable def twoAbsorbing : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 1 then 1 else 0
  prob s _ s' := if s = s' then 1 else 0

private theorem twoAbsorbing_stochastic : twoAbsorbing.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [twoAbsorbing]
    split_ifs <;> norm_num
  · simp [twoAbsorbing]

-- Both point masses are stationary, so the only policy is not ergodic.
private theorem twoAbsorbing_not_isErgodic : ¬ twoAbsorbing.IsErgodic fun _ => () := by
  rintro ⟨d, -, huniq⟩
  have h0 := huniq (fun s => if s = 0 then 1 else 0) ⟨fun s => by positivity,
    by simp, fun s' => by fin_cases s' <;> simp [twoAbsorbing]⟩
  have h1 := huniq (fun s => if s = 1 then 1 else 0) ⟨fun s => by positivity,
    by simp, fun s' => by fin_cases s' <;> simp [twoAbsorbing]⟩
  have := congrFun (h0.trans h1.symm) 0
  simp at this

-- So the class `Π^{T,ε}_M` is empty for every `T` and `ε`: its only policy is not ergodic.
example (T : ℕ) (ε : ℝ) : twoAbsorbing.mixingPolicies T ε = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun π hπ => twoAbsorbing_not_isErgodic ?_
  have hπ' : π = fun _ => () := funext fun _ => rfl
  exact hπ' ▸ hπ.1

-- From an absorbing state `i`, the `T`-step return is the payoff of `i` for every `T ≥ 1`.
private theorem twoAbsorbing_tStepReturn (i : Fin 2) {T : ℕ} (hT : 1 ≤ T) :
    twoAbsorbing.tStepReturn (fun _ => ()) i T = if i = 1 then 1 else 0 := by
  have hP : transitionMatrix twoAbsorbing (fun _ => ()) = 1 := by
    ext s s'
    simp [transitionMatrix, twoAbsorbing, Matrix.one_apply]
  rw [tStepReturn_eq_inv_mul_sum twoAbsorbing_stochastic, hP]
  simp only [one_pow, Matrix.one_mulVec, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hT)
  rw [← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  rfl

private theorem twoAbsorbing_tendsto (i : Fin 2) :
    Tendsto (twoAbsorbing.tStepReturn (fun _ => ()) i) atTop
      (𝓝 (if i = 1 then 1 else 0)) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun _ hT =>
    (twoAbsorbing_tStepReturn i hT).symm⟩)

-- The two states give the different limits `0` and `1`, so the asymptotic return is `0`.
example : twoAbsorbing.asymptoticReturn (fun _ => ()) = 0 := by
  have hno : ¬ ∃! c : ℝ, ∀ i, Tendsto (twoAbsorbing.tStepReturn (fun _ => ()) i) atTop (𝓝 c) := by
    rintro ⟨c, hc, -⟩
    have h0 := tendsto_nhds_unique (hc 0) (twoAbsorbing_tendsto 0)
    have h1 := tendsto_nhds_unique (hc 1) (twoAbsorbing_tendsto 1)
    simp at h0 h1
    linarith
  exact asymptoticReturn_eq_zero hno

/-! ### One state with a constant payoff -/

-- One state paying `2`, with its only transition back to itself.
private noncomputable def constant : MDP Unit Unit ℝ where
  reward _ _ := 2
  prob _ _ _ := 1

private theorem constant_stochastic : constant.Stochastic :=
  ⟨fun _ _ _ => by norm_num [constant], fun _ _ => by simp [constant]⟩

private theorem constant_tStepReturn {T : ℕ} (hT : 1 ≤ T) :
    constant.tStepReturn (fun _ => ()) () T = 2 := by
  have hP : transitionMatrix constant (fun _ => ()) = 1 := by
    ext s s'
    simp [transitionMatrix, constant]
  rw [tStepReturn_eq_inv_mul_sum constant_stochastic, hP]
  simp only [one_pow, Matrix.one_mulVec, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hT)
  rw [← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  rfl

-- With zero steps the average is read as `0`, unlike every later `T`-step return.
example : constant.tStepReturn (fun _ => ()) () 0 = 0 := by
  simp [tStepReturn]

private theorem constant_isErgodic : constant.IsErgodic fun _ => () :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp, fun _ => by simp [constant]⟩,
    fun d ⟨_, hsum, _⟩ => funext fun _ => by simpa using hsum⟩

private theorem constant_asymptoticReturn : constant.asymptoticReturn (fun _ => ()) = 2 := by
  rw [(tendsto_tStepReturn_asymptoticReturn constant_stochastic constant_isErgodic
    (d := fun _ => 1) ⟨fun _ => zero_le_one, by simp, fun _ => by simp [constant]⟩).2]
  simp [constant]

example {ε : ℝ} (hε : 0 ≤ ε) : constant.returnMixingTime (fun _ => ()) ε = 1 := by
  refine le_antisymm (returnMixingTime_le_iff.2 ⟨le_rfl, fun T' hT' _ => ?_⟩)
    (le_iInf₂ fun T hT => by exact_mod_cast hT.1)
  rw [constant_tStepReturn hT', constant_asymptoticReturn]
  simpa using hε

example {ε : ℝ} (hε : ε < 0) : constant.returnMixingTime (fun _ => ()) ε = ⊤ := by
  refine top_unique (le_iInf₂ fun T hT => ?_)
  exact absurd ((abs_nonneg _).trans (hT.2 T le_rfl ())) (not_le.2 hε)

example : constant.optMixingReturn 1 0 = 2 := by
  have hmem : (fun _ => ()) ∈ constant.mixingPolicies 1 0 :=
    ⟨constant_isErgodic, returnMixingTime_le_iff.2 ⟨le_rfl, fun T' hT' _ => by
      rw [constant_tStepReturn hT', constant_asymptoticReturn]; simp⟩⟩
  obtain ⟨⟨π, hπ, hπeq⟩, -⟩ := exists_asymptoticReturn_eq_optMixingReturn ⟨_, hmem⟩
  have hπ' : π = fun _ => () := funext fun _ => rfl
  rw [← hπeq, hπ', constant_asymptoticReturn]

/-! ### The `T`-step return of the history-dependent policy -/

example (T : ℕ) :
    constant.tStepReturn (fun _ => ()) () T =
      HistoryPolicy.truncatedDiscountedValue constant constant_stochastic
        (HistoryPolicy.ofStationary fun _ => ()) () 1 T / T :=
  tStepReturn_eq_truncatedDiscountedValue_div constant_stochastic _ _ _

end Cslib.Algorithms.Lean.MarkovDecision.ReturnMixingTimeTests
