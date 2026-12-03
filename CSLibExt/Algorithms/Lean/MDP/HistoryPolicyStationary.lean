/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stationary deterministic policies as history-dependent policies

A history-dependent randomized policy (`HistoryPolicy`) chooses an action law after every finite
history, and its trajectory laws `HistoryPolicy.law` are probability mass functions on finite
histories. This module records how these laws marginalize from one time to the previous one,
embeds deterministic stationary policies `σ : S → A` into the history-dependent class, and shows
that the discounted value of the embedded policy, defined from the trajectory laws, is the
Bellman fixed point `policyValue` of `σ`.

## Main definitions

* `HistoryPolicy.ofStationary σ`: the policy that plays `σ` at the current state after every
  history, with every action available.

## Main results

* `HistoryPolicy.sum_law_succ_mul`: integrating a function of a history of `t + 1` transitions
  against the trajectory law first over the last next state, then over the last action, and then
  over the history of `t` transitions.
* `HistoryPolicy.sum_law_succ_toReal` and `HistoryPolicy.map_fst_law_succ`: the trajectory laws
  marginalize consistently: forgetting the last action and next state of a history of `t + 1`
  transitions gives the law of the history of `t` transitions.
* `HistoryPolicy.discountedValue_ofStationary`: for `0 ≤ γ < 1`, the discounted value of the
  embedded policy from every initial state is the value `policyValue` of `σ`.

The absolute convergence of the value series, for every history-dependent policy, is
`HistoryPolicy.summable_abs_discountedReward`.

## References

* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
  and Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent and stationary
  deterministic policies, values as expected discounted sums), Lemma 1.4 (Bellman consistency
  for stationary policies), Corollary 1.5 (uniqueness of the fixed point) and Theorem 1.7 (the
  class of all, possibly non-stationary and randomized, policies).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace HistoryPolicy

variable {S A : Type u}

/-- The history-dependent policy that plays the deterministic stationary policy `σ`: after every
history it chooses `σ` of the current state with probability one. Every action is available. -/
noncomputable def ofStationary (σ : S → A) : HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.pure (σ (History.last t h))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

@[simp]
theorem ofStationary_actionLaw (σ : S → A) (t : ℕ) (h : History S A t) :
    (ofStationary σ).actionLaw t h = PMF.pure (σ (History.last t h)) :=
  rfl

variable [Fintype S] [Fintype A] [DecidableEq S]
variable {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
  (π : HistoryPolicy available) (s₀ : S)

/-- For a stochastic MDP with finitely many states and actions, integrating a function of a
history of `t + 1` transitions against the trajectory law: first over the last next state, then
over the last action, then over the history of `t` transitions. -/
theorem sum_law_succ_mul (t : ℕ) (F : History S A t → A → S → ℝ) :
    ∑ p : History S A t × (A × S), (law M hM π s₀ (t + 1) p).toReal * F p.1 p.2.1 p.2.2 =
      ∑ x : History S A t, (law M hM π s₀ t x).toReal *
        ∑ a, (π.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s * F x a s := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [law_toReal_apply_succ M hM π s₀ t x]
  have inner : ∀ a : A, (∑ s, ((law M hM π s₀ t x).toReal *
      (π.actionLaw t x a).toReal * M.prob (History.last t x) a s) * F x a s) =
      ((law M hM π s₀ t x).toReal * (π.actionLaw t x a).toReal) *
      ∑ s, M.prob (History.last t x) a s * F x a s := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [inner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Marginal consistency.** For a stochastic MDP with finitely many states and actions,
summing the trajectory law over the last action and next state of a history of `t + 1`
transitions gives the mass of its prefix. -/
theorem sum_law_succ_toReal (t : ℕ) (h : History S A t) :
    ∑ q : A × S, (law M hM π s₀ (t + 1) (h, q)).toReal = (law M hM π s₀ t h).toReal := by
  rw [Fintype.sum_prod_type]
  simp only [law_toReal_apply_succ M hM π s₀ t h]
  have hprob : ∀ a : A, (∑ s, M.prob (History.last t h) a s) = 1 :=
    fun a => hM.2 (History.last t h) a
  have hact : (∑ a, (π.actionLaw t h a).toReal) = 1 :=
    (isRowStochastic_ofPMF (fun _ : S => π.actionLaw t h)).2 s₀
  have inner : ∀ a : A, (∑ s, (law M hM π s₀ t h).toReal *
      (π.actionLaw t h a).toReal * M.prob (History.last t h) a s) =
      ((law M hM π s₀ t h).toReal * (π.actionLaw t h a).toReal) *
      ∑ s, M.prob (History.last t h) a s := by
    intro a
    rw [Finset.mul_sum]
  simp only [inner, hprob, mul_one]
  have hfac : (∑ a, (law M hM π s₀ t h).toReal * (π.actionLaw t h a).toReal) =
      (law M hM π s₀ t h).toReal * ∑ a, (π.actionLaw t h a).toReal := by
    rw [Finset.mul_sum]
  rw [hfac, hact, mul_one]

/-- **Marginal consistency**, as probability mass functions: for a stochastic MDP with finitely
many states and actions, forgetting the last action and next state of a history of `t + 1`
transitions gives the law of the history of `t` transitions. -/
theorem map_fst_law_succ (t : ℕ) :
    (law M hM π s₀ (t + 1)).map Prod.fst = law M hM π s₀ t := by
  classical
  refine PMF.ext fun h => ?_
  rw [PMF.map_apply]
  change ∑' a : History S A t × (A × S), (if h = Prod.fst a
    then law M hM π s₀ (t + 1) a else 0) = law M hM π s₀ t h
  rw [tsum_fintype, Fintype.sum_prod_type]
  have inner : ∀ x : History S A t, (∑ q : A × S, (if h = Prod.fst (x, q)
      then law M hM π s₀ (t + 1) (x, q) else 0)) =
      (if x = h then ∑ q : A × S, law M hM π s₀ (t + 1) (x, q) else 0) := by
    intro x
    by_cases hx : x = h
    · subst hx
      simp only [ite_true]
    · have hx' : ¬ h = x := fun hcon => hx hcon.symm
      simp only [hx, hx', ite_false, Finset.sum_const_zero]
  simp only [inner]
  have hsum : (∑ x : History S A t, (if x = h
      then ∑ q : A × S, law M hM π s₀ (t + 1) (x, q) else 0)) =
      ∑ q : A × S, law M hM π s₀ (t + 1) (h, q) := by
    rw [Finset.sum_eq_single h]
    · simp only [ite_true]
    · intro b _ hbh
      simp only [hbh, ite_false]
    · intro hcon
      exact absurd (Finset.mem_univ h) hcon
  rw [hsum]
  have h2 : (∑ q : A × S, law M hM π s₀ (t + 1) (h, q)) =
      ENNReal.ofReal
        (∑ q : A × S, (law M hM π s₀ (t + 1) (h, q)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (ENNReal.ofReal_toReal
      (PMF.apply_ne_top (law M hM π s₀ (t + 1)) (h, q))).symm
  rw [h2, sum_law_succ_toReal M hM π s₀ t h,
    ENNReal.ofReal_toReal (PMF.apply_ne_top (law M hM π s₀ t) h)]

private noncomputable def histpol2r_mean (σ : S → A) (f : S → ℝ) (s : S) (t : ℕ) : ℝ :=
  ∑ x : History S A t, (law M hM (ofStationary σ) s t x).toReal * f (History.last t x)

private theorem histpol2r_pure_sum {S A : Type u} [Fintype A] (σ : S → A) (t : ℕ)
    (x : History S A t) (G : A → ℝ) :
    ∑ a, ((ofStationary σ).actionLaw t x a).toReal * G a = G (σ (History.last t x)) := by
  rw [ofStationary_actionLaw]
  refine (Finset.sum_eq_single (σ (History.last t x)) ?_ ?_).trans ?_
  · intro a _ ha
    rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

private theorem histpol2r_mean_zero (σ : S → A) (f : S → ℝ) (s : S) :
    histpol2r_mean M hM σ f s 0 = f s := by
  unfold histpol2r_mean
  have hlaw : ∀ x : History S A 0, (law M hM (ofStationary σ) s 0 x).toReal
      = (ofStationary σ).weight M s 0 x :=
    fun x => law_toReal_apply M hM (ofStationary σ) s 0 x
  simp only [hlaw]
  change ∑ x : S, ((if x = s then 1 else 0) * List.prod ([] : List ℝ)) * f x = f s
  simp only [List.prod_nil, mul_one]
  calc ∑ x : S, (if x = s then 1 else 0) * f x = (if s = s then 1 else 0) * f s :=
        Finset.sum_eq_single s (fun x _ hxs => by simp [hxs])
          (fun h => (h (Finset.mem_univ s)).elim)
    _ = f s := by simp

private theorem histpol2r_mean_succ (σ : S → A) (f : S → ℝ) (s : S) (u : ℕ) :
    histpol2r_mean M hM σ f s (u + 1) = histpol2r_mean M hM σ
      (fun s₁ => ∑ s', M.prob s₁ (σ s₁) s' * f s') s u := by
  unfold histpol2r_mean
  have hT := sum_law_succ_mul M hM (ofStationary σ) s u (fun _ _ s' => f s')
  refine hT.trans ?_
  refine Finset.sum_congr rfl fun x _ => congrArg (HMul.hMul _) ?_
  exact histpol2r_pure_sum σ u x _

private theorem histpol2r_tower (σ : S → A) (s : S) (t : ℕ) (f : S → ℝ) :
    histpol2r_mean M hM σ f s (t + 1)
      = ∑ s', M.prob s (σ s) s' * histpol2r_mean M hM σ f s' t := by
  induction t generalizing f with
  | zero =>
    rw [histpol2r_mean_succ]
    simp only [histpol2r_mean_zero]
  | succ t ih =>
    have hms := histpol2r_mean_succ M hM σ f s (t + 1)
    refine hms.trans ((ih _).trans ?_)
    refine Finset.sum_congr rfl fun s' _ => congrArg (HMul.hMul _) ?_
    exact (histpol2r_mean_succ M hM σ f s' t).symm

private theorem histpol2r_expected_eq_mean (σ : S → A) (s : S) (t : ℕ) :
    expectedReward M hM (ofStationary σ) s t
      = histpol2r_mean M hM σ (fun s' => M.reward s' (σ s')) s t := by
  unfold expectedReward histpol2r_mean
  have hT := sum_law_succ_mul M hM (ofStationary σ) s t
    (fun x a _ => M.reward (History.last t x) a)
  refine hT.trans ?_
  refine Finset.sum_congr rfl fun x _ => congrArg (HMul.hMul _) ?_
  have hps := histpol2r_pure_sum σ t x
    (fun a => ∑ s', M.prob (History.last t x) a s' * M.reward (History.last t x) a)
  refine hps.trans ?_
  change ∑ s', M.prob (History.last t x) (σ (History.last t x)) s'
      * M.reward (History.last t x) (σ (History.last t x))
    = M.reward (History.last t x) (σ (History.last t x))
  rw [← Finset.sum_mul, hM.2, one_mul]

/-- **Stationary deterministic policies embed with their values.** For a stochastic MDP with
finitely many states and actions and a discount `0 ≤ γ < 1`, the discounted value of the
history-dependent policy that plays `σ`, the series of discounted expected stage rewards under
its trajectory laws, is the value `policyValue` of `σ`, the fixed point of the Bellman operator
of `σ`, from every initial state. -/
theorem discountedValue_ofStationary {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    discountedValue M hM (ofStationary σ) s₀ γ = policyValue M γ hM hγ0 hγ1 σ s₀ := by
  have hCbound : ∀ s a, |M.reward s a| ≤ ∑ s, ∑ a, |M.reward s a| := by
    intro s a
    have h1 : |M.reward s a| ≤ ∑ a, |M.reward s a| :=
      Finset.single_le_sum (fun a _ => abs_nonneg (M.reward s a)) (Finset.mem_univ a)
    have h2 : (∑ a, |M.reward s a|) ≤ ∑ s, ∑ a, |M.reward s a| :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg (M.reward s a))
        (Finset.mem_univ s)
    exact h1.trans h2
  have hsum : ∀ s : S, Summable fun t : ℕ => γ ^ t * expectedReward M hM (ofStationary σ) s t :=
    fun s => Summable.of_abs (summable_abs_discountedReward M hM (ofStationary σ) s hγ0 hγ1 hCbound)
  have htower : ∀ (s : S) (t : ℕ), expectedReward M hM (ofStationary σ) s (t + 1)
      = ∑ s', M.prob s (σ s) s' * expectedReward M hM (ofStationary σ) s' t := by
    intro s t
    have h1 := histpol2r_expected_eq_mean M hM σ s (t + 1)
    have h2 := histpol2r_tower M hM σ s t (fun s' => M.reward s' (σ s'))
    rw [h1, h2]
    refine Finset.sum_congr rfl fun s' _ => congrArg (HMul.hMul _) ?_
    exact (histpol2r_expected_eq_mean M hM σ s' t).symm
  have hVball : policyBellman M γ σ (fun s => discountedValue M hM (ofStationary σ) s γ)
      = fun s => discountedValue M hM (ofStationary σ) s γ := by
    funext s
    change M.reward s (σ s)
        + γ * ∑ s', M.prob s (σ s) s' * discountedValue M hM (ofStationary σ) s' γ
      = discountedValue M hM (ofStationary σ) s γ
    unfold discountedValue
    have hsplit : (∑' t : ℕ, γ ^ t * expectedReward M hM (ofStationary σ) s t)
        = expectedReward M hM (ofStationary σ) s 0
          + ∑' t : ℕ, γ ^ (t + 1) * expectedReward M hM (ofStationary σ) s (t + 1) := by
      have h := Summable.tsum_eq_zero_add (hsum s)
      simpa using h
    rw [hsplit]
    have hE0 : expectedReward M hM (ofStationary σ) s 0 = M.reward s (σ s) :=
      (histpol2r_expected_eq_mean M hM σ s 0).trans
        (histpol2r_mean_zero M hM σ (fun s' => M.reward s' (σ s')) s)
    rw [hE0]
    have h1 : ∀ t : ℕ, γ ^ (t + 1) * expectedReward M hM (ofStationary σ) s (t + 1)
        = γ * (γ ^ t * (∑ s', M.prob s (σ s) s' * expectedReward M hM (ofStationary σ) s' t)) := by
      intro t
      rw [htower s t, pow_succ']
      ring
    have h3 : ∀ t : ℕ, γ ^ t * (∑ s', M.prob s (σ s) s' * expectedReward M hM (ofStationary σ) s' t)
        = ∑ s', M.prob s (σ s) s' * (γ ^ t * expectedReward M hM (ofStationary σ) s' t) := by
      intro t
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      ring
    have hsum' : ∀ s' : S, Summable
        fun t : ℕ => M.prob s (σ s) s' * (γ ^ t * expectedReward M hM (ofStationary σ) s' t) :=
      fun s' => (hsum s').mul_left _
    have h4 : (∑' t : ℕ, ∑ s', M.prob s (σ s) s'
          * (γ ^ t * expectedReward M hM (ofStationary σ) s' t))
        = ∑ s', ∑' t : ℕ, M.prob s (σ s) s' * (γ ^ t * expectedReward M hM (ofStationary σ) s' t) :=
      Summable.tsum_finsetSum (fun s' _ => hsum' s')
    have htail : (∑' t : ℕ, γ ^ (t + 1) * expectedReward M hM (ofStationary σ) s (t + 1))
        = γ * ∑ s', M.prob s (σ s) s'
          * (∑' t : ℕ, γ ^ t * expectedReward M hM (ofStationary σ) s' t) := by
      rw [tsum_congr h1, tsum_mul_left, tsum_congr h3, h4]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [tsum_mul_left]
    rw [htail]
  have hP := policyBellman_policyValue hM hγ0 hγ1 σ
  have hV : (fun s => discountedValue M hM (ofStationary σ) s γ)
      = policyValue M γ hM hγ0 hγ1 σ :=
    eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 σ hVball
  have hPV : policyValue M γ hM hγ0 hγ1 σ s₀
      = policyBellman M γ σ (policyValue M γ hM hγ0 hγ1 σ) s₀ := (congrFun hP s₀).symm
  rw [hPV, ← hV]
  exact (congrFun hVball s₀).symm

end HistoryPolicy
end Cslib.Algorithms.Lean.MarkovDecision
