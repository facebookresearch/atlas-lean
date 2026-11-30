/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# The Gittins index of a finite Markov arm

A finite Markov arm is a Markov chain on a finite state space `S` with a row-stochastic
transition matrix `P` and a reward `r : S → ℝ`. Its finite trajectories are the histories
`History S Unit t` of the one-action Markov decision process `mrpMDP P r`, with the law
`HistoryPolicy.law` of the unique policy of that process. Time is counted from `0`: a history
with `t` transitions ends in the state `S_t`, which is the source's `S_{t+1}`.

A stopping rule `ρ : StoppingRule S` decides after every finite history whether to stop. Since
`ρ t` reads only the history up to time `t`, the first time `τ` at which `ρ` says stop is a
stopping time of the natural filtration of the chain; for a finite state space every stopping
time of that filtration (finite or not) arises this way. The rule is running at time `t`,
`ρ.running t h`, when it has not stopped at any time `u ≤ t`, that is when `t < τ`. Never
stopping (`τ = ∞`) is allowed. `stoppedSum X α ρ f x` is `E_x[∑_{t < τ} α^t f(S_t)]`.

* `MarkovArm.retirementValue X α γ x` is the value `v_γ(x)` of the discounted retirement game
  (Lattimore and Szepesvári, Eq. (35.7)): the supremum over all stopping rules of
  `E_x[∑_{t < τ} α^t (r(S_t) - γ)]`.
* `MarkovArm.gittinsIndex X α x` is the Gittins index in ratio form (Eq. (35.9)): the supremum
  over the stopping rules that do not stop at time `0` (`τ ≥ 1`, the source's `τ ≥ 2`) of
  `E_x[∑_{t < τ} α^t r(S_t)] / E_x[∑_{t < τ} α^t]`.
* `MarkovArm.fairCharge X α x` is the fair charge, the source's definition (35.8) of the index:
  the smallest charge `γ` with `v_γ(x) = 0`.
* `MarkovArm.prevailingCharge g t h` is the prevailing charge `min_{u ≤ t} g(S_u)` along a
  history.

## Main statements

* `expect_succ`, `stoppedSum_eq`, `abs_stoppedSum_le`: the first-step decompositions of the
  trajectory law and of stopped sums, and the bound on stopped sums.
* `ratio_le_gittinsIndex`, `ratio_firstExit_eq_gittinsIndex`: the index is an upper bound of
  every ratio, and it is attained by the first exit after time `0` from the set of states of
  higher index (Lemma 35.7(c)); `r_le_gittinsIndex`, `gittinsIndex_le`: it lies between the
  current reward and any upper bound of the reward.
* `retirementValue_eq_zero_iff`, `fairCharge_eq_gittinsIndex`: `v_γ(x) = 0` exactly when
  `g(x) ≤ γ`, so the definitions (35.8) and (35.9) agree (Exercise 35.6).
* `retirementValue_eq_max`, `retirementValue_eq_of_le_gittinsIndex`: the Wald–Bellman equation
  of the retirement game and its form below the index (Lemma 35.7(a), (b)).
* `stoppedSum_firstExit`, `gittinsIndex_eq_inv_mulVec`: the first-exit sums solve the linear
  system of the continuation region, and the index is the ratio
  `(e_x^T (I - α Q_C)^{-1} r) / (e_x^T (I - α Q_C)^{-1} 1)` (Section 35.5).
* `tsum_expect_reward_eq_tsum_expect_prevailingCharge`: the expected discounted reward of the
  arm played forever equals its expected discounted prevailing charge (Part 1 of the proof of
  Theorem 35.9, with equality, for a single arm).

The discount satisfies `0 ≤ α < 1`; the source takes `α ∈ (0, 1)`. Assumption 35.6 holds for
every finite arm, since the reward is bounded.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  author copy: Section 35.4.1, pp. 447–449 (Eqs. (35.7)–(35.9), Assumption 35.6, Lemma 35.7);
  Section 35.4.2, pp. 449–453 (Theorem 35.9 and Part 1 of its proof, p. 452); Section 35.5,
  pp. 453–454; Exercises 35.6 and 35.7, p. 458.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- A finite Markov arm: a row-stochastic transition matrix on the states and a reward. -/
structure MarkovArm (S : Type) [Fintype S] [DecidableEq S] where
  /-- The transition matrix: `P x y` is the probability of moving from `x` to `y`. -/
  P : Matrix S S ℝ
  /-- The transition matrix is row-stochastic. -/
  P_mem : P ∈ rowStochastic ℝ S
  /-- The reward collected in each state. -/
  r : S → ℝ

/-- A deterministic stopping rule for a Markov arm: `ρ t h = true` means stop at time `t`
after observing the history `h` of the first `t` transitions. -/
abbrev StoppingRule (S : Type) : Type := (t : ℕ) → History S Unit t → Bool

/-- Prepend a state to a history: `History.cons x t h` starts in `x`, moves to the initial
state of `h` and then follows `h`. -/
def History.cons {S : Type} (x : S) : (t : ℕ) → History S Unit t → History S Unit (t + 1)
  | 0, s => (x, (), s)
  | t + 1, h => (History.cons x t h.1, (), h.2.2)

namespace StoppingRule

variable {S : Type}

/-- `ρ.running t h`: the rule has not stopped at any time `u ≤ t` along `h`, i.e. `t < τ`. -/
def running (ρ : StoppingRule S) : (t : ℕ) → History S Unit t → Bool
  | 0, h => !ρ 0 h
  | t + 1, h => ρ.running t h.1 && !ρ (t + 1) h

open scoped Classical in
/-- The first exit from `C` after time `0`: stop at the first time `t ≥ 1` at which the state
is not in `C`. -/
noncomputable def firstExit (C : Set S) : StoppingRule S :=
  fun t h => decide (t ≠ 0 ∧ History.last t h ∉ C)

/-- The rule after a first step from `x`: `ρ.shift x` decides at time `t` on a history `h`
as `ρ` decides at time `t + 1` on `History.cons x t h`. -/
def shift (ρ : StoppingRule S) (x : S) : StoppingRule S :=
  fun t h => ρ (t + 1) (History.cons x t h)

end StoppingRule

namespace MarkovArm

variable {S : Type} [Fintype S] [DecidableEq S] (X : MarkovArm S)

/-- The policy of a one-action process, which plays its only action. -/
noncomputable def playPolicy : HistoryPolicy (fun _ : S => (Set.univ : Set Unit)) where
  actionLaw _ _ := PMF.pure ()
  available_mass _ _ a ha := (ha (Set.mem_univ a)).elim

/-- The one-action Markov decision process of the arm. -/
def mdp : MDP S Unit ℝ := Simplex.mrpMDP X.P X.r

theorem mdp_stochastic : X.mdp.Stochastic := Simplex.mrpMDP_stochastic X.P_mem X.r

/-- The law of the first `t` transitions of the arm started from `x`. -/
noncomputable def law (x : S) (t : ℕ) : PMF (History S Unit t) :=
  HistoryPolicy.law X.mdp X.mdp_stochastic playPolicy x t

/-- The expectation of a function of the first `t` transitions of the arm started from `x`. -/
noncomputable def expect (x : S) (t : ℕ) (f : History S Unit t → ℝ) : ℝ :=
  ∑ h : History S Unit t, (X.law x t h).toReal * f h

/-- `E_x[∑_{t < τ} α^t f(S_t)]`, where `τ` is the first time the rule `ρ` stops. This is the
intended stopped discounted sum for `0 ≤ α < 1`; outside that range the series takes Lean's
default `tsum` values. -/
noncomputable def stoppedSum (α : ℝ) (ρ : StoppingRule S) (f : S → ℝ) (x : S) : ℝ :=
  ∑' t : ℕ, α ^ t *
    X.expect x t (fun h => if ρ.running t h then f (History.last t h) else 0)

/-- The value `v_γ(x)` of the discounted retirement game with charge `γ` (Eq. (35.7)): the
supremum over all stopping rules of `E_x[∑_{t < τ} α^t (r(S_t) - γ)]`. This is the intended
retirement value for `0 ≤ α < 1`; outside that range, the supremum takes Lean's default
values. -/
noncomputable def retirementValue (α γ : ℝ) (x : S) : ℝ :=
  ⨆ ρ : StoppingRule S, X.stoppedSum α ρ (fun s => X.r s - γ) x

/-- The Gittins index in ratio form (Eq. (35.9)): the supremum, over the stopping rules that do
not stop at time `0`, of the expected discounted reward up to the stopping time divided by the
expected discounted time. This is the intended index for `0 ≤ α < 1`; outside that range, the
supremum takes Lean's default values. -/
noncomputable def gittinsIndex (α : ℝ) (x : S) : ℝ :=
  ⨆ ρ : {ρ : StoppingRule S // ρ 0 x = false},
    X.stoppedSum α ρ.1 X.r x / X.stoppedSum α ρ.1 (fun _ => 1) x

/-- The fair charge (Eq. (35.8)): the smallest charge for which retiring at once is optimal.
This is the intended fair charge for `0 ≤ α < 1`; outside that range, the infimum takes Lean's
default values. -/
noncomputable def fairCharge (α : ℝ) (x : S) : ℝ :=
  sInf {γ : ℝ | X.retirementValue α γ x = 0}

/-- The prevailing charge `min_{u ≤ t} g(S_u)` along a history with `t` transitions. -/
noncomputable def prevailingCharge (g : S → ℝ) : (t : ℕ) → History S Unit t → ℝ
  | 0, h => g (History.last 0 h)
  | t + 1, h => min (prevailingCharge g t h.1) (g (History.last (t + 1) h))

open scoped Classical in
/-- The transition matrix restricted to moves into `C`: `(Q_C)_{xy} = P_{xy} 1_C(y)`. -/
noncomputable def restrictTo (C : Set S) : Matrix S S ℝ :=
  fun x y => if y ∈ C then X.P x y else 0

variable {α : ℝ}

private def gittins_s0a_x_tail {S' : Type} : (t : ℕ) → History S' Unit (t + 1) → History S' Unit t
  | 0, h => h.2.2
  | t + 1, h => (gittins_s0a_x_tail t h.1, (), h.2.2)

private theorem gittins_s0a_x_origin_cons {S' : Type} (x : S') (t : ℕ)
    (h : History S' Unit t) :
    History.origin (t + 1) (History.cons x t h) = x := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t ih => intro h; obtain ⟨h₁, u, s⟩ := h; cases u; exact ih h₁

private theorem gittins_s0a_x_tail_cons {S' : Type} (x : S') (t : ℕ)
    (h : History S' Unit t) :
    gittins_s0a_x_tail t (History.cons x t h) = h := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    obtain ⟨h₁, u, s⟩ := h
    cases u
    change (gittins_s0a_x_tail t (History.cons x t h₁), (), s) = (h₁, (), s)
    rw [ih]

private theorem gittins_s0a_x_cons_origin_tail {S' : Type} (t : ℕ)
    (H : History S' Unit (t + 1)) :
    History.cons (History.origin (t + 1) H) t (gittins_s0a_x_tail t H) = H := by
  revert H
  induction t with
  | zero =>
    intro H
    obtain ⟨x, u, s⟩ := H
    cases u
    rfl
  | succ t ih =>
    intro H
    obtain ⟨H₁, u, s⟩ := H
    cases u
    change (History.cons (History.origin (t + 1) H₁) t
      (gittins_s0a_x_tail t H₁), (), s) = (H₁, (), s)
    rw [ih]

private theorem gittins_s0a_x_last_cons {S' : Type} (x : S') (t : ℕ)
    (h : History S' Unit t) :
    History.last (t + 1) (History.cons x t h) = History.last t h := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t _ =>
    intro h
    obtain ⟨h₁, u, s⟩ := h
    cases u
    rfl

private def gittins_s0a_x_equiv {S' : Type} (t : ℕ) :
    (S' × History S' Unit t) ≃ History S' Unit (t + 1) where
  toFun p := History.cons p.1 t p.2
  invFun H := (History.origin (t + 1) H, gittins_s0a_x_tail t H)
  left_inv p := by
    obtain ⟨y, h⟩ := p
    change (History.origin (t + 1) (History.cons y t h),
      gittins_s0a_x_tail t (History.cons y t h)) = (y, h)
    rw [gittins_s0a_x_origin_cons, gittins_s0a_x_tail_cons]
  right_inv H := gittins_s0a_x_cons_origin_tail t H

private theorem gittins_s0a_x_actionLaw_toReal {S' : Type} (t : ℕ)
    (h : History S' Unit t) (a : Unit) :
    (playPolicy.actionLaw t h a).toReal = 1 := by
  have h1 : playPolicy.actionLaw t h = PMF.pure () := rfl
  rw [h1]
  have ha : a = () := rfl
  rw [ha, PMF.pure_apply_self]
  exact ENNReal.toReal_one

private theorem gittins_s0a_x_law_zero_self (y : S) : (X.law y 0 y).toReal = 1 := by
  have h1 : (X.law y 0 y).toReal
      = (HistoryPolicy.law X.mdp X.mdp_stochastic playPolicy y 0 y).toReal := rfl
  rw [h1, HistoryPolicy.law_toReal_apply]
  simp only [HistoryPolicy.weight, HistoryPolicy.factors, History.origin]
  simp

private theorem gittins_s0a_x_law_origin_ne (s₀ : S) (t : ℕ) (h : History S Unit t)
    (hne : History.origin t h ≠ s₀) : (X.law s₀ t h).toReal = 0 := by
  have h1 : (X.law s₀ t h).toReal
      = (HistoryPolicy.law X.mdp X.mdp_stochastic playPolicy s₀ t h).toReal := rfl
  rw [h1, HistoryPolicy.law_toReal_apply]
  simp only [HistoryPolicy.weight]
  rw [ite_eq_right hne, zero_mul]

private theorem gittins_s0a_x_law_cons (x : S) (t : ℕ) (h : History S Unit t) :
    (X.law x (t + 1) (History.cons x t h)).toReal
      = X.P x (History.origin t h) * (X.law (History.origin t h) t h).toReal := by
  revert h
  induction t with
  | zero =>
    intro h
    have hcons : History.cons x 0 h = (x, (), h) := rfl
    have horig : History.origin 0 h = h := rfl
    rw [hcons, horig]
    have hsucc : (X.law x (0 + 1) (x, (), h)).toReal
        = (X.law x 0 x).toReal * (playPolicy.actionLaw 0 x ()).toReal
          * X.mdp.prob (History.last 0 x) () h :=
      HistoryPolicy.law_toReal_apply_succ X.mdp X.mdp_stochastic playPolicy x 0 x () h
    rw [hsucc, gittins_s0a_x_law_zero_self X x, gittins_s0a_x_law_zero_self X h,
      gittins_s0a_x_actionLaw_toReal]
    have hprob : X.mdp.prob (History.last (A := Unit) 0 x) () h = X.P x h := rfl
    rw [hprob]
    ring
  | succ t ih =>
    intro h
    obtain ⟨h₁, u, s⟩ := h
    cases u
    have hcons : History.cons x (t + 1) (h₁, (), s)
        = (History.cons x t h₁, (), s) := rfl
    have horig : History.origin (t + 1) (h₁, (), s) = History.origin t h₁ := rfl
    rw [hcons, horig]
    have hsucc1 : (X.law x (t + 1 + 1) (History.cons x t h₁, (), s)).toReal
        = (X.law x (t + 1) (History.cons x t h₁)).toReal
          * (playPolicy.actionLaw (t + 1) (History.cons x t h₁) ()).toReal
          * X.mdp.prob (History.last (t + 1) (History.cons x t h₁)) () s :=
      HistoryPolicy.law_toReal_apply_succ X.mdp X.mdp_stochastic playPolicy x
        (t + 1) (History.cons x t h₁) () s
    have hsucc2 : (X.law (History.origin t h₁) (t + 1) (h₁, (), s)).toReal
        = (X.law (History.origin t h₁) t h₁).toReal
          * (playPolicy.actionLaw t h₁ ()).toReal
          * X.mdp.prob (History.last t h₁) () s :=
      HistoryPolicy.law_toReal_apply_succ X.mdp X.mdp_stochastic playPolicy
        (History.origin t h₁) t h₁ () s
    rw [hsucc1, hsucc2, ih, gittins_s0a_x_actionLaw_toReal,
      gittins_s0a_x_actionLaw_toReal, gittins_s0a_x_last_cons]
    ring

/-- **First-step decomposition** of the trajectory law: condition on the first transition. -/
theorem expect_succ (x : S) (t : ℕ) (F : History S Unit (t + 1) → ℝ) :
    X.expect x (t + 1) F =
      ∑ y, X.P x y * X.expect y t (fun h => F (History.cons x t h)) := by
  change (∑ H : History S Unit (t + 1), (X.law x (t + 1) H).toReal * F H)
      = ∑ y, X.P x y * ∑ h : History S Unit t,
        (X.law y t h).toReal * F (History.cons x t h)
  have hLHS : (∑ H : History S Unit (t + 1), (X.law x (t + 1) H).toReal * F H)
      = ∑ h : History S Unit t, X.P x (History.origin t h)
        * (X.law (History.origin t h) t h).toReal * F (History.cons x t h) := by
    calc (∑ H : History S Unit (t + 1), (X.law x (t + 1) H).toReal * F H)
        = ∑ p : S × History S Unit t,
            (X.law x (t + 1) (History.cons p.1 t p.2)).toReal
              * F (History.cons p.1 t p.2) :=
          (Fintype.sum_equiv (gittins_s0a_x_equiv t) _ _ (fun p => rfl)).symm
      _ = ∑ y, ∑ h : History S Unit t,
            (X.law x (t + 1) (History.cons y t h)).toReal
              * F (History.cons y t h) :=
          Fintype.sum_prod_type _
      _ = ∑ h : History S Unit t,
            (X.law x (t + 1) (History.cons x t h)).toReal
              * F (History.cons x t h) := by
          refine Fintype.sum_eq_single x ?_
          intro y hy
          apply Finset.sum_eq_zero
          intro h _
          have ho : History.origin (t + 1) (History.cons y t h) = y :=
            gittins_s0a_x_origin_cons y t h
          have hl : (X.law x (t + 1) (History.cons y t h)).toReal = 0 :=
            gittins_s0a_x_law_origin_ne X x (t + 1) _ (by rwa [ho])
          rw [hl, zero_mul]
      _ = ∑ h : History S Unit t, X.P x (History.origin t h)
            * (X.law (History.origin t h) t h).toReal
            * F (History.cons x t h) := by
          apply Finset.sum_congr rfl
          intro h _
          rw [gittins_s0a_x_law_cons]
  have hRHS : (∑ y, X.P x y * ∑ h : History S Unit t,
        (X.law y t h).toReal * F (History.cons x t h))
      = ∑ h : History S Unit t, X.P x (History.origin t h)
        * (X.law (History.origin t h) t h).toReal * F (History.cons x t h) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    have hzero : ∀ y : S, y ≠ History.origin t h →
        X.P x y * ((X.law y t h).toReal * F (History.cons x t h)) = 0 := by
      intro y hy
      have hl : (X.law y t h).toReal = 0 :=
        gittins_s0a_x_law_origin_ne X y t h (Ne.symm hy)
      rw [hl, zero_mul, mul_zero]
    rw [Fintype.sum_eq_single (History.origin t h) hzero]
    ring
  exact hLHS.trans hRHS.symm

private theorem gittins_ka_last_cons {S' : Type} (x : S') (t : ℕ) (h : History S' Unit t) :
    History.last (t + 1) (History.cons x t h) = History.last t h := by
  cases t <;> rfl

private theorem gittins_ka_running_cons {S' : Type} (ρ : StoppingRule S') (x : S') (t : ℕ)
    (h : History S' Unit t) :
    ρ.running (t + 1) (History.cons x t h) = (!ρ 0 x && (ρ.shift x).running t h) := by
  revert h
  induction t with
  | zero => intro h; exact rfl
  | succ t ih =>
    intro h
    obtain ⟨h1, a, s⟩ := h
    rw [show ρ.running (t + 1 + 1) (History.cons x (t + 1) (h1, a, s)) =
      (ρ.running (t + 1) (History.cons x t h1) &&
        !ρ (t + 1 + 1) (History.cons x (t + 1) (h1, a, s))) from rfl]
    rw [show (ρ.shift x).running (t + 1) (h1, a, s) =
      ((ρ.shift x).running t h1 &&
        !ρ (t + 1 + 1) (History.cons x (t + 1) (h1, a, s))) from rfl]
    rw [ih, Bool.and_assoc]

private theorem gittins_ka_expect_zero (x : S) (F : History S Unit 0 → ℝ) :
    X.expect x 0 F = F x := by
  have h0 : ∀ h : History S Unit 0,
      (X.law x 0 h).toReal = playPolicy.weight X.mdp x 0 h :=
    fun h => HistoryPolicy.law_toReal_apply X.mdp X.mdp_stochastic playPolicy x 0 h
  have hw : ∀ h : History S Unit 0,
      playPolicy.weight X.mdp x 0 h = (if h = x then 1 else 0) := by
    intro h
    have hrw : playPolicy.weight X.mdp x 0 h =
        (if h = x then 1 else 0) * List.prod [] := rfl
    rwa [List.prod_nil, mul_one] at hrw
  simp only [MarkovArm.expect, h0, hw, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem gittins_ka_expect_const (x : S) (t : ℕ) (c : ℝ) :
    X.expect x t (fun _ => c) = c := by
  have htsum := PMF.tsum_coe (X.law x t)
  rw [tsum_fintype] at htsum
  have hfin : ∀ h ∈ (Finset.univ : Finset (History S Unit t)), X.law x t h ≠ ⊤ :=
    fun h _ => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (X.law x t) h)
  have htoReal := ENNReal.toReal_sum hfin
  rw [htsum, ENNReal.toReal_one] at htoReal
  have hsum : ∑ h : History S Unit t, (X.law x t h).toReal = 1 := htoReal.symm
  change (∑ h : History S Unit t, (X.law x t h).toReal * c) = c
  rw [← Finset.sum_mul, hsum, one_mul]

private theorem gittins_kb_nonneg (hα0 : 0 ≤ α) (ρ : StoppingRule S) {f : S → ℝ}
    (hf : ∀ s, 0 ≤ f s) (x : S) : 0 ≤ X.stoppedSum α ρ f x := by
  unfold MarkovArm.stoppedSum
  refine tsum_nonneg fun t => ?_
  refine mul_nonneg (pow_nonneg hα0 t) ?_
  unfold MarkovArm.expect
  refine Finset.sum_nonneg fun h _ => ?_
  refine mul_nonneg ENNReal.toReal_nonneg ?_
  by_cases hr : ρ.running t h = true
  · simp only [hr, ite_true]
    exact hf _
  · simp only [hr]
    exact le_refl 0

private theorem gittins_kb_const (ρ : StoppingRule S) (c : ℝ) (x : S) :
    X.stoppedSum α ρ (fun _ => c) x = c * X.stoppedSum α ρ (fun _ => 1) x := by
  have hexp : ∀ t : ℕ, X.expect x t (fun h => if ρ.running t h then c else 0)
      = c * X.expect x t (fun h => if ρ.running t h then (1 : ℝ) else 0) := by
    intro t
    unfold MarkovArm.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true, mul_one]
      exact mul_comm _ _
    · simp only [hr, Bool.false_eq_true, ite_false, mul_zero]
  unfold MarkovArm.stoppedSum
  rw [← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [hexp t, mul_left_comm]

section StoppedSum

variable (hα0 : 0 ≤ α) (hα1 : α < 1)
include hα0 hα1

private theorem gittins_ka_tsum_expect (F : (t : ℕ) → History S Unit t → ℝ) {C : ℝ}
    (hF : ∀ t h, |F t h| ≤ C) (x : S) :
    Summable (fun t : ℕ => α ^ t * X.expect x t (F t)) ∧
      |∑' t : ℕ, α ^ t * X.expect x t (F t)| ≤ C / (1 - α) := by
  have hnn : ∀ (t : ℕ) (h : History S Unit t), 0 ≤ (X.law x t h).toReal :=
    fun _ _ => ENNReal.toReal_nonneg
  have hexp : ∀ t : ℕ, |X.expect x t (F t)| ≤ C := by
    intro t
    change |∑ h : History S Unit t, (X.law x t h).toReal * F t h| ≤ C
    calc |∑ h : History S Unit t, (X.law x t h).toReal * F t h|
        ≤ ∑ h : History S Unit t, |(X.law x t h).toReal * F t h| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ h : History S Unit t, (X.law x t h).toReal * |F t h| := by
          apply Finset.sum_congr rfl
          intro h _
          rw [abs_mul, abs_of_nonneg (hnn t h)]
      _ ≤ ∑ h : History S Unit t, (X.law x t h).toReal * C :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hF t h) (hnn t h)
      _ = C := gittins_ka_expect_const X x t C
  have hgeo : Summable (fun t : ℕ => α ^ t) := summable_geometric_of_lt_one hα0 hα1
  have hg : Summable (fun t : ℕ => C * α ^ t) := hgeo.mul_left C
  have hpow : ∀ t : ℕ, 0 ≤ α ^ t := fun t => pow_nonneg hα0 t
  have hnorm : ∀ t : ℕ, ‖α ^ t * X.expect x t (F t)‖ ≤ C * α ^ t := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpow t)]
    calc α ^ t * |X.expect x t (F t)| ≤ α ^ t * C :=
          mul_le_mul_of_nonneg_left (hexp t) (hpow t)
      _ = C * α ^ t := mul_comm _ _
  have hsum : Summable (fun t : ℕ => α ^ t * X.expect x t (F t)) :=
    Summable.of_norm_bounded hg hnorm
  have htsum : (∑' t : ℕ, C * α ^ t) = C / (1 - α) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1, div_eq_mul_inv]
  refine ⟨hsum, ?_⟩
  rw [abs_le]
  constructor
  · have hlow : ∀ t : ℕ, -(C * α ^ t) ≤ α ^ t * X.expect x t (F t) := by
      intro t
      have h := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hexp t)) (hpow t)
      have heq : α ^ t * -C = -(C * α ^ t) := by ring
      rwa [heq] at h
    have h1 := Summable.tsum_le_tsum hlow hg.neg hsum
    rw [tsum_neg, htsum] at h1
    exact h1
  · have hup : ∀ t : ℕ, α ^ t * X.expect x t (F t) ≤ C * α ^ t := by
      intro t
      have h := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hexp t)) (hpow t)
      rwa [mul_comm (α ^ t) C] at h
    have h2 := Summable.tsum_le_tsum hup hsum hg
    rwa [htsum] at h2

/-- For a discount `0 ≤ α < 1`, a stopped sum of a function bounded by `C` in absolute value
is bounded by `C / (1 - α)`. -/
theorem abs_stoppedSum_le (ρ : StoppingRule S) {f : S → ℝ} {C : ℝ} (hf : ∀ s, |f s| ≤ C)
    (x : S) : |X.stoppedSum α ρ f x| ≤ C / (1 - α) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg (f x)) (hf x)
  have hF : ∀ (t : ℕ) (h : History S Unit t),
      |(if ρ.running t h then f (History.last t h) else 0)| ≤ C := by
    intro t h
    by_cases hr : ρ.running t h = true
    · rw [ite_eq_left hr]
      exact hf _
    · rw [ite_eq_right hr, abs_zero]
      exact hC
  exact (gittins_ka_tsum_expect X hα0 hα1
    (fun t h => if ρ.running t h then f (History.last t h) else 0) hF x).2

/-- **First-step decomposition** of a stopped sum for a discount `0 ≤ α < 1`: stop at once, or
collect `f x` and continue with the shifted rule from the next state. -/
theorem stoppedSum_eq (ρ : StoppingRule S) (f : S → ℝ) (x : S) :
    X.stoppedSum α ρ f x =
      if ρ 0 x then 0 else f x + α * ∑ y, X.P x y * X.stoppedSum α (ρ.shift x) f y := by
  by_cases hρ : ρ 0 x = true
  · rw [ite_eq_left hρ]
    have hterm : ∀ t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then f (History.last t h) else 0) = 0 := by
      intro t
      cases t with
      | zero =>
        rw [gittins_ka_expect_zero]
        simp [StoppingRule.running, hρ]
      | succ t =>
        rw [expect_succ]
        have h1 : ∀ h : History S Unit t, (if ρ.running (t + 1) (History.cons x t h)
            then f (History.last (t + 1) (History.cons x t h)) else (0 : ℝ)) = 0 := by
          intro h
          simp [gittins_ka_running_cons, hρ]
        simp only [h1, MarkovArm.expect, mul_zero, Finset.sum_const_zero]
    have hfun : (fun t : ℕ => α ^ t * X.expect x t
        fun h => if ρ.running t h then f (History.last t h) else 0) = fun _ => 0 :=
      funext hterm
    unfold stoppedSum
    rw [hfun, tsum_zero]
  · rw [ite_eq_right hρ]
    have hρf : ρ 0 x = false := by
      rwa [Bool.not_eq_true] at hρ
    have hbound : ∀ (t : ℕ) (h : History S Unit t),
        |(if ρ.running t h then f (History.last t h) else (0 : ℝ))| ≤ ∑ s, |f s| := by
      intro t h
      split
      · exact Finset.single_le_sum (fun s _ => abs_nonneg (f s)) (Finset.mem_univ _)
      · rw [abs_zero]
        exact Finset.sum_nonneg (fun s _ => abs_nonneg _)
    obtain ⟨hsum, -⟩ := gittins_ka_tsum_expect X hα0 hα1
      (fun t h => if ρ.running t h then f (History.last t h) else 0) hbound x
    have hsplit : (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then f (History.last t h) else 0))
        = (α ^ 0 * X.expect x 0
          (fun h => if ρ.running 0 h then f (History.last 0 h) else 0))
          + ∑' n : ℕ, α ^ (n + 1) * X.expect x (n + 1)
            (fun h => if ρ.running (n + 1) h then f (History.last (n + 1) h) else 0) :=
      hsum.tsum_eq_zero_add
    have h0 : α ^ 0 * X.expect x 0
        (fun h => if ρ.running 0 h then f (History.last 0 h) else 0) = f x := by
      rw [pow_zero, one_mul, gittins_ka_expect_zero]
      simp [StoppingRule.running, History.last, hρf]
    have hstep : ∀ n : ℕ, α ^ (n + 1) * X.expect x (n + 1)
        (fun h => if ρ.running (n + 1) h then f (History.last (n + 1) h) else 0)
        = α * ∑ y, X.P x y * (α ^ n * X.expect y n
          (fun h => if (ρ.shift x).running n h then f (History.last n h) else 0)) := by
      intro n
      rw [expect_succ]
      have hF : ∀ h : History S Unit n, (if ρ.running (n + 1) (History.cons x n h)
          then f (History.last (n + 1) (History.cons x n h)) else (0 : ℝ))
          = (if (ρ.shift x).running n h then f (History.last n h) else 0) := by
        intro h
        simp [gittins_ka_running_cons, gittins_ka_last_cons, hρf]
      simp only [hF, pow_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    have hbound' : ∀ (t : ℕ) (h : History S Unit t),
        |(if (ρ.shift x).running t h then f (History.last t h) else (0 : ℝ))|
          ≤ ∑ s, |f s| := by
      intro t h
      split
      · exact Finset.single_le_sum (fun s _ => abs_nonneg (f s)) (Finset.mem_univ _)
      · rw [abs_zero]
        exact Finset.sum_nonneg (fun s _ => abs_nonneg _)
    have hsum' : ∀ y : S, Summable (fun n : ℕ => α ^ n * X.expect y n
        (fun h => if (ρ.shift x).running n h then f (History.last n h) else 0)) :=
      fun y => (gittins_ka_tsum_expect X hα0 hα1
        (fun t h => if (ρ.shift x).running t h then f (History.last t h) else 0) hbound' y).1
    have hexch : (∑' n : ℕ, ∑ y, X.P x y * (α ^ n * X.expect y n
          (fun h => if (ρ.shift x).running n h then f (History.last n h) else 0)))
        = ∑ y, ∑' n : ℕ, X.P x y * (α ^ n * X.expect y n
          (fun h => if (ρ.shift x).running n h then f (History.last n h) else 0)) :=
      Summable.tsum_finsetSum (fun y _ => (hsum' y).mul_left (X.P x y))
    have htail : (∑' n : ℕ, α ^ (n + 1) * X.expect x (n + 1)
        (fun h => if ρ.running (n + 1) h then f (History.last (n + 1) h) else 0))
        = α * ∑ y, X.P x y * X.stoppedSum α (ρ.shift x) f y := by
      have hfun : (fun n : ℕ => α ^ (n + 1) * X.expect x (n + 1)
          (fun h => if ρ.running (n + 1) h then f (History.last (n + 1) h) else 0))
          = (fun n : ℕ => α * ∑ y, X.P x y * (α ^ n * X.expect y n
            (fun h => if (ρ.shift x).running n h then f (History.last n h) else 0))) :=
        funext hstep
      rw [hfun, tsum_mul_left, hexch]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      have hfold : (∑' n : ℕ, α ^ n * X.expect y n
          (fun h => if (ρ.shift x).running n h then f (History.last n h) else 0))
          = X.stoppedSum α (ρ.shift x) f y := rfl
      rw [tsum_mul_left, hfold]
    have hunfold : X.stoppedSum α ρ f x = (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then f (History.last t h) else 0)) := rfl
    rw [hunfold, hsplit, h0, htail]

private theorem gittins_kb_add (ρ : StoppingRule S) (f g : S → ℝ) (x : S) :
    X.stoppedSum α ρ (fun s => f s + g s) x = X.stoppedSum α ρ f x + X.stoppedSum α ρ g x := by
  have hexp : ∀ t : ℕ, X.expect x t
      (fun h => if ρ.running t h then f (History.last t h) + g (History.last t h) else 0)
      = X.expect x t (fun h => if ρ.running t h then f (History.last t h) else 0)
        + X.expect x t (fun h => if ρ.running t h then g (History.last t h) else 0) := by
    intro t
    unfold MarkovArm.expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true, mul_add]
    · simp only [hr, Bool.false_eq_true, ite_false, mul_zero, add_zero]
  have hbound_f : ∀ t : ℕ, ∀ h : History S Unit t,
      |if ρ.running t h then f (History.last t h) else 0| ≤ ∑ s, |f s| := by
    intro t h
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true]
      exact Finset.single_le_sum (fun s _ => abs_nonneg (f s)) (Finset.mem_univ _)
    · simp only [hr, Bool.false_eq_true, ite_false, abs_zero]
      exact Finset.sum_nonneg fun s _ => abs_nonneg _
  have hbound_g : ∀ t : ℕ, ∀ h : History S Unit t,
      |if ρ.running t h then g (History.last t h) else 0| ≤ ∑ s, |g s| := by
    intro t h
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true]
      exact Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ _)
    · simp only [hr, Bool.false_eq_true, ite_false, abs_zero]
      exact Finset.sum_nonneg fun s _ => abs_nonneg _
  have hsum_f : Summable fun t : ℕ => α ^ t * X.expect x t
      (fun h => if ρ.running t h then f (History.last t h) else 0) :=
    (gittins_ka_tsum_expect X hα0 hα1 _ hbound_f x).1
  have hsum_g : Summable fun t : ℕ => α ^ t * X.expect x t
      (fun h => if ρ.running t h then g (History.last t h) else 0) :=
    (gittins_ka_tsum_expect X hα0 hα1 _ hbound_g x).1
  have htsum : (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then f (History.last t h) + g (History.last t h) else 0))
      = (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then f (History.last t h) else 0))
        + (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then g (History.last t h) else 0)) := by
    rw [← Summable.tsum_add hsum_f hsum_g]
    refine tsum_congr fun t => ?_
    rw [hexp t, mul_add]
  unfold MarkovArm.stoppedSum
  exact htsum

private theorem gittins_kb_mono (ρ : StoppingRule S) {f g : S → ℝ} (hfg : ∀ s, f s ≤ g s)
    (x : S) : X.stoppedSum α ρ f x ≤ X.stoppedSum α ρ g x := by
  have hexp : ∀ t : ℕ, X.expect x t
      (fun h => if ρ.running t h then f (History.last t h) else 0)
      ≤ X.expect x t (fun h => if ρ.running t h then g (History.last t h) else 0) := by
    intro t
    unfold MarkovArm.expect
    refine Finset.sum_le_sum fun h _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true]
      exact hfg _
    · simp only [hr, Bool.false_eq_true, ite_false]
      exact le_refl 0
  have hbound_f : ∀ t : ℕ, ∀ h : History S Unit t,
      |if ρ.running t h then f (History.last t h) else 0| ≤ ∑ s, |f s| := by
    intro t h
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true]
      exact Finset.single_le_sum (fun s _ => abs_nonneg (f s)) (Finset.mem_univ _)
    · simp only [hr, Bool.false_eq_true, ite_false, abs_zero]
      exact Finset.sum_nonneg fun s _ => abs_nonneg _
  have hbound_g : ∀ t : ℕ, ∀ h : History S Unit t,
      |if ρ.running t h then g (History.last t h) else 0| ≤ ∑ s, |g s| := by
    intro t h
    by_cases hr : ρ.running t h = true
    · simp only [hr, ite_true]
      exact Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ _)
    · simp only [hr, Bool.false_eq_true, ite_false, abs_zero]
      exact Finset.sum_nonneg fun s _ => abs_nonneg _
  have hsum_f : Summable fun t : ℕ => α ^ t * X.expect x t
      (fun h => if ρ.running t h then f (History.last t h) else 0) :=
    (gittins_ka_tsum_expect X hα0 hα1 _ hbound_f x).1
  have hsum_g : Summable fun t : ℕ => α ^ t * X.expect x t
      (fun h => if ρ.running t h then g (History.last t h) else 0) :=
    (gittins_ka_tsum_expect X hα0 hα1 _ hbound_g x).1
  have hle : ∀ t : ℕ, α ^ t * X.expect x t
      (fun h => if ρ.running t h then f (History.last t h) else 0)
      ≤ α ^ t * X.expect x t
        (fun h => if ρ.running t h then g (History.last t h) else 0) :=
    fun t => mul_le_mul_of_nonneg_left (hexp t) (pow_nonneg hα0 t)
  have htsum : (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then f (History.last t h) else 0))
      ≤ (∑' t : ℕ, α ^ t * X.expect x t
        (fun h => if ρ.running t h then g (History.last t h) else 0)) :=
    Summable.tsum_le_tsum hle hsum_f hsum_g
  unfold MarkovArm.stoppedSum
  exact htsum

private theorem gittins_kb_sub_const (ρ : StoppingRule S) (f : S → ℝ) (c : ℝ) (x : S) :
    X.stoppedSum α ρ (fun s => f s - c) x =
      X.stoppedSum α ρ f x - c * X.stoppedSum α ρ (fun _ => 1) x := by
  have hfun : (fun s => f s - c) = fun s => f s + -c := by
    funext s
    simp [sub_eq_add_neg]
  have hadd := gittins_kb_add X hα0 hα1 ρ f (fun _ => -c) x
  have hconst := gittins_kb_const (α := α) X ρ (-c) x
  rw [hfun, hadd, hconst]
  ring

private theorem gittins_kb_one_le (ρ : StoppingRule S) (x : S) (hρ : ρ 0 x = false) :
    1 ≤ X.stoppedSum α ρ (fun _ => 1) x := by
  rw [stoppedSum_eq X hα0 hα1 ρ (fun _ => 1) x]
  simp only [hρ, Bool.false_eq_true, ite_false]
  refine le_add_of_nonneg_right ?_
  refine mul_nonneg hα0 ?_
  refine Finset.sum_nonneg fun y _ => ?_
  refine mul_nonneg (Matrix.nonneg_of_mem_rowStochastic X.P_mem) ?_
  exact gittins_kb_nonneg X hα0 (ρ.shift x) (fun _ => zero_le_one) y

private theorem gittins_kb_bddAbove (γ : ℝ) (x : S) :
    BddAbove (Set.range fun ρ : StoppingRule S => X.stoppedSum α ρ (fun s => X.r s - γ) x) := by
  refine ⟨(∑ s, |X.r s - γ|) / (1 - α), ?_⟩
  rintro y ⟨ρ, rfl⟩
  exact (le_abs_self _).trans
    (abs_stoppedSum_le X hα0 hα1 ρ (fun s => Finset.single_le_sum
      (fun t _ => abs_nonneg (X.r t - γ)) (Finset.mem_univ s)) x)

private theorem gittins_kb_retirementValue_nonneg (γ : ℝ) (x : S) :
    0 ≤ X.retirementValue α γ x := by
  have h0 : X.stoppedSum α (fun _ _ => true) (fun s => X.r s - γ) x = 0 := by
    rw [stoppedSum_eq X hα0 hα1 _ _ _]
    simp only [ite_true]
  have hle : X.stoppedSum α (fun _ _ => true) (fun s => X.r s - γ) x
      ≤ ⨆ ρ : StoppingRule S, X.stoppedSum α ρ (fun s => X.r s - γ) x :=
    le_ciSup (gittins_kb_bddAbove X hα0 hα1 γ x) (fun _ _ => true)
  rw [h0] at hle
  unfold MarkovArm.retirementValue
  exact hle

private theorem gittins_kc_eq_zero_of_abs_le {ι : Type} [Finite ι] (D : S → ι → ℝ)
    (μ : S → ι → ι) (hD : ∀ y i, |D y i| ≤ α * ∑ w, X.P y w * |D w (μ y i)|) (y : S) (i : ι) :
    D y i = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ
    (fun p : S × ι => |D p.1 p.2|) ⟨(y, i), Finset.mem_univ (y, i)⟩
  have hPnn : ∀ a b, 0 ≤ X.P a b :=
    fun a b => Matrix.nonneg_of_mem_rowStochastic X.P_mem
  have hPsum : ∀ a, ∑ b, X.P a b = 1 :=
    fun a => Matrix.sum_row_of_mem_rowStochastic X.P_mem a
  have havg : ∀ a j, ∑ w, X.P a w * |D w j| ≤ |D z.1 z.2| := by
    intro a j
    calc ∑ w, X.P a w * |D w j|
        ≤ ∑ w, X.P a w * |D z.1 z.2| :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (hz (w, j) (Finset.mem_univ (w, j))) (hPnn a w)
      _ = |D z.1 z.2| := by rw [← Finset.sum_mul, hPsum a, one_mul]
  have hMle : |D z.1 z.2| ≤ α * |D z.1 z.2| :=
    le_trans (hD z.1 z.2) (mul_le_mul_of_nonneg_left (havg z.1 (μ z.1 z.2)) hα0)
  have hM0 : |D z.1 z.2| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hlt : α * |D z.1 z.2| < 1 * |D z.1 z.2| :=
      mul_lt_mul_of_pos_right hα1 hcon
    rw [one_mul] at hlt
    linarith
  have hle : |D y i| ≤ |D z.1 z.2| := hz (y, i) (Finset.mem_univ (y, i))
  have hzero : |D y i| = 0 := le_antisymm (le_trans hle hM0) (abs_nonneg _)
  exact abs_eq_zero.mp hzero

private theorem gittins_kc_nonpos_of_le (D : S → ℝ)
    (hD : ∀ y, D y ≤ α * ∑ w, X.P y w * max 0 (D w)) (y : S) : D y ≤ 0 := by
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ
    (fun w => max 0 (D w)) ⟨y, Finset.mem_univ y⟩
  have hPnn : ∀ a b, 0 ≤ X.P a b :=
    fun a b => Matrix.nonneg_of_mem_rowStochastic X.P_mem
  have hPsum : ∀ a, ∑ b, X.P a b = 1 :=
    fun a => Matrix.sum_row_of_mem_rowStochastic X.P_mem a
  have havg : ∀ a, ∑ w, X.P a w * max 0 (D w) ≤ max 0 (D z) := by
    intro a
    calc ∑ w, X.P a w * max 0 (D w)
        ≤ ∑ w, X.P a w * max 0 (D z) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (hz w (Finset.mem_univ w)) (hPnn a w)
      _ = max 0 (D z) := by rw [← Finset.sum_mul, hPsum a, one_mul]
  have hDz : D z ≤ α * max 0 (D z) :=
    le_trans (hD z) (mul_le_mul_of_nonneg_left (havg z) hα0)
  have hMnn : 0 ≤ max 0 (D z) := le_max_left 0 (D z)
  have hMle : max 0 (D z) ≤ α * max 0 (D z) := by
    rcases le_total (D z) 0 with h | h
    · exact (max_eq_left h).trans_le (mul_nonneg hα0 hMnn)
    · exact (max_eq_right h).trans_le hDz
  have hM0 : max 0 (D z) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hlt : α * max 0 (D z) < 1 * max 0 (D z) :=
      mul_lt_mul_of_pos_right hα1 hcon
    rw [one_mul] at hlt
    linarith
  exact le_trans (le_trans (le_max_right 0 (D y)) (hz y (Finset.mem_univ y))) hM0

private theorem gittins_kc_retirementValue_le {γ γ' : ℝ} (hγ : γ ≤ γ') (y : S) :
    X.retirementValue α γ' y ≤ X.retirementValue α γ y ∧
      X.retirementValue α γ y ≤ X.retirementValue α γ' y + (γ' - γ) / (1 - α) := by
  constructor
  · apply ciSup_le
    intro ρ
    calc X.stoppedSum α ρ (fun s => X.r s - γ') y
        ≤ X.stoppedSum α ρ (fun s => X.r s - γ) y :=
          gittins_kb_mono X hα0 hα1 ρ (fun s => by linarith) y
      _ ≤ X.retirementValue α γ y :=
          le_ciSup (gittins_kb_bddAbove X hα0 hα1 γ y) ρ
  · apply ciSup_le
    intro ρ
    have hmono : X.stoppedSum α ρ (fun s => X.r s - γ') y ≤
        X.retirementValue α γ' y :=
      le_ciSup (gittins_kb_bddAbove X hα0 hα1 γ' y) ρ
    have hone : X.stoppedSum α ρ (fun _ => 1) y ≤ 1 / (1 - α) := by
      have hmem : |X.stoppedSum α ρ (fun _ => 1) y| ≤ 1 / (1 - α) :=
        abs_stoppedSum_le X hα0 hα1 ρ (fun s => by simp) y
      exact le_trans (le_abs_self _) hmem
    have hdecomp : X.stoppedSum α ρ (fun s => X.r s - γ) y =
        X.stoppedSum α ρ (fun s => X.r s - γ') y +
          (γ' - γ) * X.stoppedSum α ρ (fun _ => 1) y := by
      have h1 := gittins_kb_sub_const X hα0 hα1 ρ X.r γ y
      have h2 := gittins_kb_sub_const X hα0 hα1 ρ X.r γ' y
      linear_combination h1 - h2
    have hmul : (γ' - γ) * X.stoppedSum α ρ (fun _ => 1) y ≤
        (γ' - γ) / (1 - α) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hone (sub_nonneg.mpr hγ)
    calc X.stoppedSum α ρ (fun s => X.r s - γ) y
        = X.stoppedSum α ρ (fun s => X.r s - γ') y +
            (γ' - γ) * X.stoppedSum α ρ (fun _ => 1) y := hdecomp
      _ ≤ X.retirementValue α γ' y +
            (γ' - γ) * X.stoppedSum α ρ (fun _ => 1) y :=
          add_le_add hmono (le_refl _)
      _ ≤ X.retirementValue α γ' y + (γ' - γ) / (1 - α) :=
          add_le_add (le_refl _) hmul

private theorem gittins_s3_x_stoppedSum_shift_of_mem (C : Set S) (f : S → ℝ) (x y : S)
    (hy : y ∈ C) :
    X.stoppedSum α ((StoppingRule.firstExit C).shift x) f y =
      X.stoppedSum α (StoppingRule.firstExit C) f y := by
  have h1 : (StoppingRule.firstExit C).shift x 0 y = false := by
    simp only [StoppingRule.shift, StoppingRule.firstExit, gittins_ka_last_cons,
      decide_eq_false_iff_not]
    exact fun h => h.2 hy
  have h2 : StoppingRule.firstExit C 0 y = false := by
    simp only [StoppingRule.firstExit, decide_eq_false_iff_not]
    exact fun h => h.1 rfl
  have hshift : ((StoppingRule.firstExit C).shift x).shift y =
      (StoppingRule.firstExit C).shift y := by
    funext t h
    have g1 : ((((StoppingRule.firstExit C).shift x).shift y) t h = true ↔
        History.last t h ∉ C) := by
      simp only [StoppingRule.shift, StoppingRule.firstExit, decide_eq_true_eq,
        gittins_ka_last_cons]
      exact ⟨fun hh => hh.2, fun hh => ⟨by omega, hh⟩⟩
    have g2 : (((StoppingRule.firstExit C).shift y) t h = true ↔
        History.last t h ∉ C) := by
      simp only [StoppingRule.shift, StoppingRule.firstExit, decide_eq_true_eq,
        gittins_ka_last_cons]
      exact ⟨fun hh => hh.2, fun hh => ⟨by omega, hh⟩⟩
    have bool_eq : ∀ {b1 b2 : Bool} {R : Prop}, (b1 = true ↔ R) →
        (b2 = true ↔ R) → b1 = b2 := by
      intro b1 b2 R h1 h2
      cases b1 <;> cases b2 <;> simp_all
    exact bool_eq g1 g2
  conv_lhs => rw [X.stoppedSum_eq hα0 hα1]
  conv_rhs => rw [X.stoppedSum_eq hα0 hα1]
  rw [h1, h2, hshift]

private theorem gittins_s3_x_stoppedSum_shift_of_not_mem (C : Set S) (f : S → ℝ) (x y : S)
    (hy : y ∉ C) :
    X.stoppedSum α ((StoppingRule.firstExit C).shift x) f y = 0 := by
  have h1 : (StoppingRule.firstExit C).shift x 0 y = true := by
    simp only [StoppingRule.shift, StoppingRule.firstExit, gittins_ka_last_cons,
      decide_eq_true_eq]
    exact ⟨by omega, hy⟩
  rw [X.stoppedSum_eq hα0 hα1]
  simp [h1]

open scoped Classical in
private theorem gittins_s3_stoppedSum_firstExit (C : Set S) (f : S → ℝ) (x : S) :
    X.stoppedSum α (StoppingRule.firstExit C) f x =
      f x + α * ∑ y, X.P x y *
        (if y ∈ C then X.stoppedSum α (StoppingRule.firstExit C) f y else 0) := by
  conv_lhs => rw [X.stoppedSum_eq hα0 hα1]
  have hx : StoppingRule.firstExit C 0 x = false := by
    simp only [StoppingRule.firstExit, decide_eq_false_iff_not]
    exact fun h => h.1 rfl
  conv_lhs => simp [hx]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ C
  · rw [ite_eq_left hy]
    congr 1
    exact X.gittins_s3_x_stoppedSum_shift_of_mem hα0 hα1 C f x y hy
  · rw [ite_eq_right hy]
    congr 1
    exact X.gittins_s3_x_stoppedSum_shift_of_not_mem hα0 hα1 C f x y hy

private theorem gittins_s2a_le_bellman (γ : ℝ) (x : S) :
    X.retirementValue α γ x ≤
      max 0 (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) := by
  have hP : ∀ y, 0 ≤ X.P x y :=
    fun y => (mem_rowStochastic_iff_sum.mp X.P_mem).1 x y
  refine ciSup_le fun ρ => ?_
  rw [X.stoppedSum_eq hα0 hα1]
  cases hρ : ρ 0 x
  · simp only [Bool.false_eq_true, ite_false]
    refine le_trans ?_ (le_max_right _ _)
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hα0) _
    refine Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hP y)
    exact le_ciSup (X.gittins_kb_bddAbove hα0 hα1 γ y) _
  · simp only [ite_true]
    exact le_max_left _ _

private theorem gittins_s2a_exists_fixed (γ : ℝ) :
    ∃ W : S → ℝ, ∀ x, W x = max 0 (X.r x - γ + α * ∑ y, X.P x y * W y) := by
  have hP : ∀ x y, 0 ≤ X.P x y :=
    fun x y => (mem_rowStochastic_iff_sum.mp X.P_mem).1 x y
  have hrow : ∀ x, ∑ y, X.P x y = 1 :=
    fun x => (mem_rowStochastic_iff_sum.mp X.P_mem).2 x
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ a - b)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith : a - b ≤ 0)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_zero, abs_zero]
      exact abs_nonneg _
  set T : (S → ℝ) → (S → ℝ) :=
    fun V x => max 0 (X.r x - γ + α * ∑ y, X.P x y * V y) with hT
  have hcoord : ∀ x : S, ∀ U V : S → ℝ, dist (T U x) (T V x) ≤ α * dist U V := by
    intro x U V
    have hPabs : ∀ z, |X.P x z| = X.P x z := fun z => abs_of_nonneg (hP x z)
    have hdiff : (X.r x - γ + α * ∑ y, X.P x y * U y) -
          (X.r x - γ + α * ∑ y, X.P x y * V y)
        = α * ∑ y, X.P x y * (U y - V y) := by
      have e : (∑ y, X.P x y * U y) - ∑ y, X.P x y * V y
          = ∑ y, X.P x y * (U y - V y) := by
        rw [← Finset.sum_sub_distrib]
        simp only [mul_sub]
      calc (X.r x - γ + α * ∑ y, X.P x y * U y) -
            (X.r x - γ + α * ∑ y, X.P x y * V y)
          = α * ((∑ y, X.P x y * U y) - ∑ y, X.P x y * V y) := by ring
        _ = α * ∑ y, X.P x y * (U y - V y) := by rw [e]
    have hsum : |∑ y, X.P x y * (U y - V y)| ≤ dist U V := by
      calc |∑ y, X.P x y * (U y - V y)| ≤ ∑ y, |X.P x y * (U y - V y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y, X.P x y * |U y - V y| := by
            simp only [abs_mul, hPabs]
        _ ≤ ∑ y, X.P x y * dist U V := by
            refine Finset.sum_le_sum fun y _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hP x y)
            rw [← Real.dist_eq]
            exact (dist_pi_le_iff dist_nonneg).mp le_rfl y
        _ = dist U V := by
            rw [← Finset.sum_mul, hrow x, one_mul]
    simp only [hT]
    rw [Real.dist_eq]
    refine le_trans (hmax _ _) ?_
    rw [hdiff, abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul_of_nonneg_left hsum hα0
  have hlip : LipschitzWith (⟨α, hα0⟩ : NNReal) T := by
    refine LipschitzWith.of_dist_le_mul fun U V => ?_
    change dist (T U) (T V) ≤ α * dist U V
    rw [dist_pi_le_iff (mul_nonneg hα0 dist_nonneg)]
    intro x
    exact hcoord x U V
  have hcon : ContractingWith (⟨α, hα0⟩ : NNReal) T := ⟨hα1, hlip⟩
  refine ⟨ContractingWith.fixedPoint T hcon, fun x => ?_⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt hcon
  exact (congrFun hfix x).symm

open scoped Classical in
private theorem gittins_s2b_stoppedSum_markov {γ : ℝ} {W : S → ℝ}
    (hW : ∀ x, W x = max 0 (X.r x - γ + α * ∑ y, X.P x y * W y)) (x : S) :
    X.stoppedSum α (fun t h => decide (W (History.last t h) = 0)) (fun s => X.r s - γ) x =
      W x := by
  have hP : ∀ a b, 0 ≤ X.P a b := (mem_rowStochastic_iff_sum.mp X.P_mem).1
  have hshift : ∀ x : S,
      StoppingRule.shift (fun t h => decide (W (History.last t h) = 0)) x =
        (fun t h => decide (W (History.last t h) = 0)) := by
    intro x
    funext t h
    change decide (W (History.last (t + 1) (History.cons x t h)) = 0) =
      decide (W (History.last t h) = 0)
    rw [gittins_ka_last_cons]
  have hU : ∀ y : S, X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
      (fun s => X.r s - γ) y =
      if W y = 0 then 0
        else X.r y - γ + α * ∑ w, X.P y w *
          X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
            (fun s => X.r s - γ) w := by
    intro y
    have h := stoppedSum_eq X hα0 hα1 (fun t h => decide (W (History.last t h) = 0))
      (fun s => X.r s - γ) y
    rw [hshift] at h
    by_cases hWy : W y = 0
    · have hlast : History.last (A := Unit) 0 y = y := rfl
      rw [hlast] at h
      simpa [hWy] using h
    · have hlast : History.last (A := Unit) 0 y = y := rfl
      rw [hlast] at h
      simpa [hWy] using h
  have hDbound : ∀ y : S, ∀ _i : Unit,
      |X.stoppedSum α (fun t h => decide (W (History.last t h) = 0)) (fun s => X.r s - γ) y -
          W y| ≤
        α * ∑ w, X.P y w *
          |X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
            (fun s => X.r s - γ) w - W w| := by
    intro y _i
    by_cases hWy : W y = 0
    · have hUy : X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
          (fun s => X.r s - γ) y = 0 := by
        simp [hU y, hWy]
      have hle : (0 : ℝ) ≤ α * ∑ w, X.P y w *
          |X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
            (fun s => X.r s - γ) w - W w| :=
        mul_nonneg hα0
          (Finset.sum_nonneg fun w _ => mul_nonneg (hP y w) (abs_nonneg _))
      simpa [hUy, hWy] using hle
    · have hUy : X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
          (fun s => X.r s - γ) y =
          X.r y - γ + α * ∑ w, X.P y w *
            X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
              (fun s => X.r s - γ) w := by
        simp [hU y, hWy]
      have hA : 0 < X.r y - γ + α * ∑ w, X.P y w * W w := by
        by_contra hcon
        have hcon' : X.r y - γ + α * ∑ w, X.P y w * W w ≤ 0 := not_lt.mp hcon
        have h0 : W y = 0 := by rw [hW y, max_eq_left hcon']
        exact hWy h0
      have hWy_eq : W y = X.r y - γ + α * ∑ w, X.P y w * W w := by
        rw [hW y, max_eq_right hA.le]
      have hD : X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
          (fun s => X.r s - γ) y - W y =
          α * ∑ w, X.P y w *
            (X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
              (fun s => X.r s - γ) w - W w) := by
        rw [hUy, hWy_eq]
        have hring : ∀ a b c : ℝ, (a + α * b) - (a + α * c) = α * (b - c) :=
          fun a b c => by ring
        rw [hring, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro w _
        simp only [mul_sub]
      rw [hD, abs_mul, abs_of_nonneg hα0]
      refine mul_le_mul_of_nonneg_left ?_ hα0
      have h := norm_sum_le Finset.univ (fun w => X.P y w *
        (X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
          (fun s => X.r s - γ) w - W w))
      simp only [Real.norm_eq_abs] at h
      refine h.trans (Finset.sum_le_sum ?_)
      intro w _
      rw [abs_mul, abs_of_nonneg (hP y w)]
  have hfin : X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
      (fun s => X.r s - γ) x - W x = 0 :=
    gittins_kc_eq_zero_of_abs_le X hα0 hα1
      (fun (x : S) (_ : Unit) => X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
        (fun s => X.r s - γ) x - W x)
      (fun (_ : S) (_ : Unit) => ()) hDbound x ()
  exact sub_eq_zero.mp hfin

private theorem gittins_s2b_retirementValue_eq_max (γ : ℝ) (x : S) :
    X.retirementValue α γ x =
      max 0 (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) := by
  have hP : ∀ a b, 0 ≤ X.P a b := (mem_rowStochastic_iff_sum.mp X.P_mem).1
  obtain ⟨W, hW⟩ := gittins_s2a_exists_fixed X hα0 hα1 γ
  have hWle : ∀ y, W y ≤ X.retirementValue α γ y := by
    intro y
    have hmark := gittins_s2b_stoppedSum_markov X hα0 hα1 hW y
    have hbdd := gittins_kb_bddAbove X hα0 hα1 γ y
    have hle : X.stoppedSum α (fun t h => decide (W (History.last t h) = 0))
        (fun s => X.r s - γ) y ≤ X.retirementValue α γ y :=
      le_ciSup hbdd (fun t h => decide (W (History.last t h) = 0))
    rw [← hmark]
    exact hle
  have hmax : ∀ a b : ℝ, max 0 a - max 0 b ≤ max 0 (a - b) := by
    intro a b
    rcases le_total a 0 with ha | ha
    · rw [max_eq_left ha]
      have h1 : (0 : ℝ) - max 0 b ≤ 0 := sub_nonpos.mpr (le_max_left 0 b)
      exact h1.trans (le_max_left 0 _)
    · rw [max_eq_right ha]
      rcases le_total b 0 with hb | hb
      · rw [max_eq_left hb]
        have h2 : (0 : ℝ) ≤ a - b := sub_nonneg.mpr (hb.trans ha)
        rw [max_eq_right h2, sub_zero]
        linarith
      · clear ha
        rw [max_eq_right hb]
        exact le_max_right _ _
  have hDle : ∀ y, X.retirementValue α γ y - W y ≤
      α * ∑ w, X.P y w * max 0 (X.retirementValue α γ w - W w) := by
    intro y
    have hbell := gittins_s2a_le_bellman X hα0 hα1 γ y
    have h1 : X.retirementValue α γ y - W y ≤
        max 0 ((X.r y - γ + α * ∑ w, X.P y w * X.retirementValue α γ w) -
          (X.r y - γ + α * ∑ w, X.P y w * W w)) :=
      (sub_le_sub hbell (hW y).ge).trans (hmax _ _)
    have hdiff : (X.r y - γ + α * ∑ w, X.P y w * X.retirementValue α γ w) -
        (X.r y - γ + α * ∑ w, X.P y w * W w) =
        α * ∑ w, X.P y w * (X.retirementValue α γ w - W w) := by
      have hring : ∀ a b c : ℝ, (a + α * b) - (a + α * c) = α * (b - c) :=
        fun a b c => by ring
      rw [hring, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro w _
      simp only [mul_sub]
    have hble : (X.r y - γ + α * ∑ w, X.P y w * X.retirementValue α γ w) -
        (X.r y - γ + α * ∑ w, X.P y w * W w) ≤
        α * ∑ w, X.P y w * max 0 (X.retirementValue α γ w - W w) := by
      rw [hdiff]
      refine mul_le_mul_of_nonneg_left ?_ hα0
      refine Finset.sum_le_sum ?_
      intro w _
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hP y w)
    have hbdd0 : (0 : ℝ) ≤ α * ∑ w, X.P y w * max 0 (X.retirementValue α γ w - W w) :=
      mul_nonneg hα0
        (Finset.sum_nonneg fun w _ => mul_nonneg (hP y w) (le_max_left 0 _))
    exact h1.trans (max_le hbdd0 hble)
  have hvW : ∀ y, X.retirementValue α γ y ≤ W y := by
    intro y
    have h := gittins_kc_nonpos_of_le X hα0 hα1
      (fun y => X.retirementValue α γ y - W y) hDle y
    exact sub_nonpos.mp h
  have heq : ∀ y, X.retirementValue α γ y = W y := fun y => le_antisymm (hvW y) (hWle y)
  rw [heq x, hW x]
  have hsum : (∑ y, X.P x y * W y) = ∑ y, X.P x y * X.retirementValue α γ y := by
    apply Finset.sum_congr rfl
    intro y _
    rw [← heq y]
  rw [hsum]

end StoppedSum

section Index

variable (hα0 : 0 ≤ α) (hα1 : α < 1)
include hα0 hα1

/-- For a discount `0 ≤ α < 1`, every ratio of a stopping rule that does not stop at time `0`
is at most the index. -/
theorem ratio_le_gittinsIndex (x : S) (ρ : StoppingRule S) (hρ : ρ 0 x = false) :
    X.stoppedSum α ρ X.r x / X.stoppedSum α ρ (fun _ => 1) x ≤ X.gittinsIndex α x := by
  have hne : Finset.univ.Nonempty := ⟨x, Finset.mem_univ x⟩
  have hmem : ∀ σ : {σ : StoppingRule S // σ 0 x = false},
      X.stoppedSum α σ.1 X.r x / X.stoppedSum α σ.1 (fun _ => 1) x ≤
        Finset.univ.sup' hne X.r := by
    intro σ
    have hpos : 0 < X.stoppedSum α σ.1 (fun _ => 1) x :=
      lt_of_lt_of_le zero_lt_one (gittins_kb_one_le X hα0 hα1 σ.1 x σ.2)
    exact (div_le_iff₀ hpos).mpr
      (calc X.stoppedSum α σ.1 X.r x
          ≤ X.stoppedSum α σ.1 (fun _ => Finset.univ.sup' hne X.r) x :=
            gittins_kb_mono X hα0 hα1 σ.1
              (fun s => Finset.le_sup' X.r (Finset.mem_univ s)) x
        _ = Finset.univ.sup' hne X.r * X.stoppedSum α σ.1 (fun _ => 1) x :=
            gittins_kb_const X σ.1 _ x)
  have hbdd : BddAbove (Set.range fun σ : {σ : StoppingRule S // σ 0 x = false} =>
      X.stoppedSum α σ.1 X.r x / X.stoppedSum α σ.1 (fun _ => 1) x) :=
    ⟨Finset.univ.sup' hne X.r, by rintro _ ⟨σ, rfl⟩; exact hmem σ⟩
  exact le_ciSup hbdd ⟨ρ, hρ⟩

/-- For a discount `0 ≤ α < 1`, the index is at least the current reward: stop at time `1`
(the source's `τ = 2`). -/
theorem r_le_gittinsIndex (x : S) : X.r x ≤ X.gittinsIndex α x := by
  have hstop : ∀ (f : S → ℝ) (y : S),
      X.stoppedSum α (StoppingRule.shift (fun t _ => decide (t = 1)) x) f y = 0 := by
    intro f y
    have hc : StoppingRule.shift (fun t _ => decide (t = 1)) x 0 y = true := rfl
    rw [stoppedSum_eq X hα0 hα1 _ f y]
    simp [hc]
  have hsum : ∀ (f : S → ℝ),
      X.stoppedSum α (fun t _ => decide (t = 1)) f x = f x := by
    intro f
    rw [stoppedSum_eq X hα0 hα1 _ f x]
    simp [hstop f]
  have h := ratio_le_gittinsIndex X hα0 hα1 x (fun t _ => decide (t = 1)) rfl
  have h1 : X.stoppedSum α (fun t _ => decide (t = 1)) X.r x = X.r x := hsum X.r
  have h2 : X.stoppedSum α (fun t _ => decide (t = 1)) (fun _ => 1) x = 1 := hsum _
  rw [h1, h2, div_one] at h
  exact h

/-- For a discount `0 ≤ α < 1`, the index is at most any upper bound of the reward. Together
with `r_le_gittinsIndex`, this gives the source's Section 35.5 remark that the largest index
is the largest reward; this declaration proves the upper bound. -/
theorem gittinsIndex_le {c : ℝ} (hc : ∀ y, X.r y ≤ c) (x : S) : X.gittinsIndex α x ≤ c := by
  have hmem : ∀ σ : {σ : StoppingRule S // σ 0 x = false},
      X.stoppedSum α σ.1 X.r x / X.stoppedSum α σ.1 (fun _ => 1) x ≤ c := by
    intro σ
    have hpos : 0 < X.stoppedSum α σ.1 (fun _ => 1) x :=
      lt_of_lt_of_le zero_lt_one (gittins_kb_one_le X hα0 hα1 σ.1 x σ.2)
    exact (div_le_iff₀ hpos).mpr
      (calc X.stoppedSum α σ.1 X.r x
          ≤ X.stoppedSum α σ.1 (fun _ => c) x := gittins_kb_mono X hα0 hα1 σ.1 hc x
        _ = c * X.stoppedSum α σ.1 (fun _ => 1) x := gittins_kb_const X σ.1 c x)
  exact @ciSup_le _ _ _ ⟨⟨fun _ _ => false, rfl⟩⟩ _ _ hmem

private theorem gittins_f_retirementValue_eq_zero {γ : ℝ} {x : S}
    (h : X.gittinsIndex α x ≤ γ) : X.retirementValue α γ x = 0 := by
  refine le_antisymm ?_ (X.gittins_kb_retirementValue_nonneg hα0 hα1 γ x)
  have hne : Nonempty (StoppingRule S) := ⟨fun _ _ => false⟩
  refine @ciSup_le _ _ _ hne _ _ (fun ρ => ?_)
  cases hρ : ρ 0 x
  · have hsub := X.gittins_kb_sub_const hα0 hα1 ρ X.r γ x
    have hT0 : (0 : ℝ) < X.stoppedSum α ρ (fun _ => 1) x :=
      lt_of_lt_of_le zero_lt_one (X.gittins_kb_one_le hα0 hα1 ρ x hρ)
    have hN : X.stoppedSum α ρ X.r x ≤ γ * X.stoppedSum α ρ (fun _ => 1) x :=
      ((div_le_iff₀ hT0).mp (X.ratio_le_gittinsIndex hα0 hα1 x ρ hρ)).trans
        (mul_le_mul_of_nonneg_right h (le_of_lt hT0))
    rw [hsub]
    exact sub_nonpos.mpr hN
  · rw [X.stoppedSum_eq hα0 hα1 ρ _ x, hρ]
    change (0 : ℝ) ≤ 0
    exact le_rfl

private theorem gittins_f_retirementValue_pos {γ : ℝ} {x : S}
    (h : γ < X.gittinsIndex α x) : 0 < X.retirementValue α γ x := by
  have hne : Nonempty {ρ : StoppingRule S // ρ 0 x = false} :=
    ⟨⟨fun _ _ => false, rfl⟩⟩
  obtain ⟨ρ, hρ⟩ := @exists_lt_of_lt_ciSup _ _ _ _ hne _ h
  have hT0 : (0 : ℝ) < X.stoppedSum α ρ.1 (fun _ => 1) x :=
    lt_of_lt_of_le zero_lt_one (X.gittins_kb_one_le hα0 hα1 ρ.1 x ρ.2)
  have hN : γ * X.stoppedSum α ρ.1 (fun _ => 1) x < X.stoppedSum α ρ.1 X.r x :=
    (lt_div_iff₀ hT0).mp hρ
  have hsub := X.gittins_kb_sub_const hα0 hα1 ρ.1 X.r γ x
  have hpos : 0 < X.stoppedSum α ρ.1 (fun s => X.r s - γ) x := by
    rw [hsub]
    exact sub_pos.mpr hN
  exact lt_of_lt_of_le hpos (le_ciSup (X.gittins_kb_bddAbove hα0 hα1 γ x) ρ.1)

private theorem gittins_s3_x_second_nonneg_of_lt (γ : ℝ) (x : S)
    (h : γ < X.gittinsIndex α x) :
    0 ≤ X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y := by
  have hpos : 0 < X.retirementValue α γ x :=
    X.gittins_f_retirementValue_pos hα0 hα1 h
  rw [X.gittins_s2b_retirementValue_eq_max hα0 hα1] at hpos
  by_cases hX : 0 ≤ X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y
  · exact hX
  · rw [max_eq_left (le_of_lt (not_le.mp hX))] at hpos
    exact absurd hpos (lt_irrefl 0)

private theorem gittins_s3_x_second_lipschitz (γ' γ : ℝ) (x : S) (hle : γ' ≤ γ) :
    (X.r x - γ' + α * ∑ y, X.P x y * X.retirementValue α γ' y) -
        (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) ≤
      (γ - γ') / (1 - α) := by
  have hP := Matrix.mem_rowStochastic_iff_sum.mp X.P_mem
  have hP0 : ∀ y, 0 ≤ X.P x y := fun y => hP.1 x y
  have hP1 : ∑ y, X.P x y = 1 := hP.2 x
  have hV : ∀ y, X.retirementValue α γ' y - X.retirementValue α γ y ≤
      (γ - γ') / (1 - α) := by
    intro y
    have h := (X.gittins_kc_retirementValue_le hα0 hα1 hle y).2
    linarith
  have hsum : ∑ y, X.P x y * (X.retirementValue α γ' y - X.retirementValue α γ y) ≤
      (γ - γ') / (1 - α) := by
    calc ∑ y, X.P x y * (X.retirementValue α γ' y - X.retirementValue α γ y)
        ≤ ∑ y, X.P x y * ((γ - γ') / (1 - α)) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hV y) (hP0 y)
      _ = (γ - γ') / (1 - α) := by rw [← Finset.sum_mul, hP1, one_mul]
  have hexpand : (X.r x - γ' + α * ∑ y, X.P x y * X.retirementValue α γ' y) -
        (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) =
      (γ - γ') + α * ∑ y, X.P x y * (X.retirementValue α γ' y -
        X.retirementValue α γ y) := by
    have hsub : ∀ y, X.P x y * (X.retirementValue α γ' y - X.retirementValue α γ y) =
        X.P x y * X.retirementValue α γ' y - X.P x y * X.retirementValue α γ y :=
      fun y => mul_sub _ _ _
    simp only [hsub, Finset.sum_sub_distrib]
    ring
  have hne : (1 : ℝ) - α ≠ 0 := ne_of_gt (sub_pos.mpr hα1)
  have heq : (γ - γ') + α * ((γ - γ') / (1 - α)) = (γ - γ') / (1 - α) := by
    field_simp
    ring
  rw [hexpand]
  have hαmul := mul_le_mul_of_nonneg_left hsum hα0
  linarith [hαmul, heq]

private theorem gittins_s3_retirementValue_eq {γ : ℝ} {x : S} (h : γ ≤ X.gittinsIndex α x) :
    X.retirementValue α γ x = X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y := by
  rw [X.gittins_s2b_retirementValue_eq_max hα0 hα1]
  apply max_eq_right
  rcases lt_or_eq_of_le h with hlt | heq
  · exact X.gittins_s3_x_second_nonneg_of_lt hα0 hα1 γ x hlt
  · by_contra hneg
    have hneg : (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) < 0 :=
      not_le.mp hneg
    have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr hα1
    have hne : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
    set γ' := γ + (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) * (1 - α) / 2
      with hγ'def
    have hγ'lt : γ' < γ := by
      rw [hγ'def]
      have hT : (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) * (1 - α) / 2 <
          0 := by
        have hmul := mul_neg_of_neg_of_pos hneg h1α
        linarith
      linarith
    have hlt' : γ' < X.gittinsIndex α x := by
      rw [← heq]
      exact hγ'lt
    have hX' : 0 ≤ X.r x - γ' + α * ∑ y, X.P x y * X.retirementValue α γ' y :=
      X.gittins_s3_x_second_nonneg_of_lt hα0 hα1 γ' x hlt'
    have hlip : (X.r x - γ' + α * ∑ y, X.P x y * X.retirementValue α γ' y) -
        (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) ≤ (γ - γ') / (1 - α) :=
      X.gittins_s3_x_second_lipschitz hα0 hα1 γ' γ x (le_of_lt hγ'lt)
    have hsub : γ - γ' =
        -(X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) * (1 - α) / 2 := by
      rw [hγ'def]
      ring
    have hdiv : (γ - γ') / (1 - α) =
        -(X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) / 2 := by
      rw [hsub]
      field_simp
    linarith [hlip, hX', hdiv, hneg]

/-- **Lemma 35.7(c).** For a discount `0 ≤ α < 1`, the first exit after time `0` from the
states of strictly higher index attains the supremum in the ratio form of the index. -/
theorem ratio_firstExit_eq_gittinsIndex (x : S) :
    X.stoppedSum α (StoppingRule.firstExit {y | X.gittinsIndex α x < X.gittinsIndex α y})
        X.r x /
      X.stoppedSum α (StoppingRule.firstExit {y | X.gittinsIndex α x < X.gittinsIndex α y})
        (fun _ => 1) x =
      X.gittinsIndex α x := by
  set γ : ℝ := X.gittinsIndex α x with hγ
  set C : Set S := {y | γ < X.gittinsIndex α y} with hC
  set U : S → ℝ := fun y =>
    X.stoppedSum α (StoppingRule.firstExit C) (fun s => X.r s - γ) y
  set v : S → ℝ := fun y => X.retirementValue α γ y
  have memC : ∀ y : S, y ∈ C ↔ γ < X.gittinsIndex α y := by
    intro y
    simp only [hC, Set.mem_ofPred_eq]
  have hρ : StoppingRule.firstExit C 0 x = false := rfl
  have hPnonneg : ∀ y w : S, 0 ≤ X.P y w :=
    (mem_rowStochastic_iff_sum.mp X.P_mem).1
  have hv0 : ∀ y : S, y ∉ C → v y = 0 := by
    intro y hy
    have hle : X.gittinsIndex α y ≤ γ :=
      not_lt.mp fun h => hy ((memC y).mpr h)
    exact gittins_f_retirementValue_eq_zero X hα0 hα1 hle
  have hvB : ∀ y : S, γ ≤ X.gittinsIndex α y →
      v y = X.r y - γ + α * ∑ w, X.P y w * v w := by
    intro y hy
    exact gittins_s3_retirementValue_eq X hα0 hα1 hy
  have hU : ∀ y : S,
      U y = X.r y - γ + α * ∑ w, X.P y w * (if w ∈ C then U w else 0) :=
    fun y => gittins_s3_stoppedSum_firstExit X hα0 hα1 C (fun s => X.r s - γ) y
  have hDbound : ∀ y : S, ∀ _ : Unit, |if y ∈ C then U y - v y else 0| ≤
      α * ∑ w, X.P y w * |if w ∈ C then U w - v w else 0| := by
    intro y _
    by_cases hy : y ∈ C
    · have hUy := hU y
      have hvy := hvB y (le_of_lt ((memC y).mp hy))
      have hB : (∑ w, X.P y w * v w) =
          ∑ w, X.P y w * (if w ∈ C then v w else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w ∈ C
        · simp only [hw, ite_true]
        · simp only [hw, ite_false, hv0 w hw, mul_zero]
      have hpt : ∀ w : S, X.P y w * (if w ∈ C then U w else 0) -
          X.P y w * (if w ∈ C then v w else 0) =
          X.P y w * (if w ∈ C then U w - v w else 0) := by
        intro w
        by_cases hw : w ∈ C
        · simp only [hw, ite_true]
          ring
        · simp only [hw, ite_false]
          ring
      have hAB : (∑ w, X.P y w * (if w ∈ C then U w else 0)) -
          (∑ w, X.P y w * (if w ∈ C then v w else 0)) =
          ∑ w, X.P y w * (if w ∈ C then U w - v w else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        exact hpt w
      have hdiff : U y - v y =
          α * ∑ w, X.P y w * (if w ∈ C then U w - v w else 0) := by
        linear_combination hUy - hvy + α * hAB - α * hB
      simp only [hy, ite_true]
      rw [hdiff, abs_mul, abs_of_nonneg hα0]
      have hsum : |∑ w, X.P y w * (if w ∈ C then U w - v w else 0)| ≤
          ∑ w, X.P y w * |if w ∈ C then U w - v w else 0| := by
        calc |∑ w, X.P y w * (if w ∈ C then U w - v w else 0)|
            ≤ ∑ w, |X.P y w * (if w ∈ C then U w - v w else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ w, X.P y w * |if w ∈ C then U w - v w else 0| := by
              apply Finset.sum_congr rfl
              intro w _
              rw [abs_mul, abs_of_nonneg (hPnonneg y w)]
      exact mul_le_mul_of_nonneg_left hsum hα0
    · simp only [hy, ite_false, abs_zero]
      apply mul_nonneg hα0
      apply Finset.sum_nonneg
      intro w _
      apply mul_nonneg (hPnonneg y w)
      exact abs_nonneg _
  have key : ∀ w : S, (if w ∈ C then U w - v w else 0) = 0 := by
    intro w
    exact gittins_kc_eq_zero_of_abs_le X hα0 hα1
      (fun (y : S) (_ : Unit) => if y ∈ C then U y - v y else 0) (fun _ _ => ())
      hDbound w ()
  have hsumx : (∑ w, X.P x w * (if w ∈ C then U w else 0)) =
      ∑ w, X.P x w * v w := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ C
    · have h := key w
      simp only [hw, ite_true] at h
      have huv : U w = v w := sub_eq_zero.mp h
      simp only [hw, ite_true, huv]
    · simp only [hw, ite_false, hv0 w hw, mul_zero]
  have hUxv : U x = v x := by
    have hUx := hU x
    have hvx := hvB x (le_of_eq hγ)
    rw [hUx, hvx, hsumx]
  have hvx0 : v x = 0 :=
    gittins_f_retirementValue_eq_zero X hα0 hα1 (le_of_eq hγ.symm)
  have hUx0 : U x = 0 := by rw [hUxv, hvx0]
  have hsub : U x = X.stoppedSum α (StoppingRule.firstExit C) X.r x -
      γ * X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x :=
    gittins_kb_sub_const X hα0 hα1 (StoppingRule.firstExit C) X.r γ x
  rw [hUx0] at hsub
  have hS1 : 1 ≤ X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x :=
    gittins_kb_one_le X hα0 hα1 (StoppingRule.firstExit C) x hρ
  have hS1ne : X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x ≠ 0 := by
    have hpos : (0 : ℝ) < X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x :=
      lt_of_lt_of_le zero_lt_one hS1
    exact ne_of_gt hpos
  have hSr : X.stoppedSum α (StoppingRule.firstExit C) X.r x =
      γ * X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x :=
    sub_eq_zero.mp hsub.symm
  rw [hSr]
  exact mul_div_cancel_right₀ _ hS1ne

/-- For a discount `0 ≤ α < 1`, retiring at once is optimal exactly when the charge is at
least the index. -/
theorem retirementValue_eq_zero_iff (γ : ℝ) (x : S) :
    X.retirementValue α γ x = 0 ↔ X.gittinsIndex α x ≤ γ := by
  constructor
  · intro h
    by_contra hlt
    have hpos := gittins_f_retirementValue_pos X hα0 hα1 (not_le.mp hlt)
    rw [h] at hpos
    exact (lt_irrefl 0) hpos
  · exact fun h => gittins_f_retirementValue_eq_zero X hα0 hα1 h

/-- **Exercise 35.6.** For a discount `0 ≤ α < 1`, the fair charge (35.8) is the index in
ratio form (35.9). -/
theorem fairCharge_eq_gittinsIndex (x : S) : X.fairCharge α x = X.gittinsIndex α x := by
  have hset : {γ : ℝ | X.retirementValue α γ x = 0} = Set.Ici (X.gittinsIndex α x) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact retirementValue_eq_zero_iff X hα0 hα1 γ x
  unfold MarkovArm.fairCharge
  rw [hset, csInf_Ici]

end Index

section Retirement

variable (hα0 : 0 ≤ α) (hα1 : α < 1)
include hα0 hα1

/-- For a discount `0 ≤ α < 1`, the retirement value is nonnegative: stopping at once is
worth `0`. -/
theorem retirementValue_nonneg (γ : ℝ) (x : S) : 0 ≤ X.retirementValue α γ x := by
  exact gittins_kb_retirementValue_nonneg X hα0 hα1 γ x

/-- **Lemma 35.7(a).** For a discount `0 ≤ α < 1`, the Wald–Bellman equation of the
retirement game. -/
theorem retirementValue_eq_max (γ : ℝ) (x : S) :
    X.retirementValue α γ x =
      max 0 (X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y) := by
  exact gittins_s2b_retirementValue_eq_max X hα0 hα1 γ x

/-- **Lemma 35.7(b).** For a discount `0 ≤ α < 1` and a charge at most the index, playing
one more round is optimal. -/
theorem retirementValue_eq_of_le_gittinsIndex {γ : ℝ} {x : S} (h : γ ≤ X.gittinsIndex α x) :
    X.retirementValue α γ x = X.r x - γ + α * ∑ y, X.P x y * X.retirementValue α γ y := by
  exact gittins_s3_retirementValue_eq X hα0 hα1 h

end Retirement

section FirstExit

variable (hα0 : 0 ≤ α) (hα1 : α < 1)
include hα0 hα1

open scoped Classical in
/-- For a discount `0 ≤ α < 1`, the first-exit sums solve the linear system of the
continuation region `C`: `V(x) = f(x) + α ∑_{y ∈ C} P_{xy} V(y)`. -/
theorem stoppedSum_firstExit (C : Set S) (f : S → ℝ) (x : S) :
    X.stoppedSum α (StoppingRule.firstExit C) f x =
      f x + α * ∑ y, X.P x y *
        (if y ∈ C then X.stoppedSum α (StoppingRule.firstExit C) f y else 0) := by
  exact gittins_s3_stoppedSum_firstExit X hα0 hα1 C f x

/-- **Section 35.5.** For a discount `0 ≤ α < 1`, with the continuation region
`C = {y | g(x) < g(y)}` and `Q_C` the transition matrix restricted to moves into `C`, the
index is `(e_x^T (I - α Q_C)^{-1} r) / (e_x^T (I - α Q_C)^{-1} 1)`. -/
theorem gittinsIndex_eq_inv_mulVec (x : S) :
    X.gittinsIndex α x =
      ((1 - α • X.restrictTo {y | X.gittinsIndex α x < X.gittinsIndex α y})⁻¹ *ᵥ X.r) x /
        ((1 - α • X.restrictTo {y | X.gittinsIndex α x < X.gittinsIndex α y})⁻¹ *ᵥ
          fun _ => 1) x := by
  classical
  set C : Set S := {y | X.gittinsIndex α x < X.gittinsIndex α y}
  have hP : ∀ i j, 0 ≤ X.P i j := (Matrix.mem_rowStochastic_iff_sum.mp X.P_mem).1
  have hMfun : ∀ U : S → ℝ,
      (1 - α • X.restrictTo C) *ᵥ U = U - α • (X.restrictTo C *ᵥ U) := by
    intro U
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hQ : ∀ U : S → ℝ, ∀ y : S, (X.restrictTo C *ᵥ U) y =
      ∑ z, X.P y z * (if z ∈ C then U z else 0) := by
    intro U y
    change ∑ j, X.restrictTo C y j * U j =
      ∑ z, X.P y z * (if z ∈ C then U z else 0)
    apply Finset.sum_congr rfl
    intro z _
    change (if z ∈ C then X.P y z else 0) * U z =
      X.P y z * (if z ∈ C then U z else 0)
    by_cases hz : z ∈ C
    · simp only [hz, ite_true]
    · simp only [hz, ite_false, zero_mul, mul_zero]
  have hbound : ∀ V : S → ℝ, (1 - α • X.restrictTo C) *ᵥ V = 0 →
      ∀ y : S, |V y| ≤ α * ∑ w, X.P y w * |V w| := by
    intro V hV y
    have h0 := congrFun hV y
    simp only [hMfun, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hVy : V y = α * ∑ z, (if z ∈ C then X.P y z else 0) * V z := by
      have hQy : (X.restrictTo C *ᵥ V) y =
          ∑ z, (if z ∈ C then X.P y z else 0) * V z := rfl
      rw [hQy] at h0
      exact sub_eq_zero.mp h0
    rw [hVy, abs_mul, abs_of_nonneg hα0]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    calc |∑ z, (if z ∈ C then X.P y z else 0) * V z|
        ≤ ∑ z, |(if z ∈ C then X.P y z else 0) * V z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, X.P y z * |V z| := by
          apply Finset.sum_le_sum
          intro z _
          by_cases hz : z ∈ C
          · simp only [hz, ite_true, abs_mul, abs_of_nonneg (hP y z)]
            exact le_refl _
          · simp only [hz, ite_false, zero_mul, abs_zero]
            exact mul_nonneg (hP y z) (abs_nonneg _)
  have hinj : Function.Injective (1 - α • X.restrictTo C).mulVec := by
    intro a b hab
    have h0 : (1 - α • X.restrictTo C) *ᵥ (a - b) = 0 := by
      rw [Matrix.mulVec_sub, hab, sub_self]
    have hV0 : ∀ y : S, (a - b) y = 0 := by
      intro y
      exact X.gittins_kc_eq_zero_of_abs_le (ι := Unit) hα0 hα1
        (fun y _ => (a - b) y) (fun _ _ => ()) (fun y' _ => hbound (a - b) h0 y') y ()
    funext y
    have hy := hV0 y
    rwa [Pi.sub_apply, sub_eq_zero] at hy
  have hunit : IsUnit (1 - α • X.restrictTo C) :=
    Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet : IsUnit (1 - α • X.restrictTo C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have key : ∀ f : S → ℝ, (1 - α • X.restrictTo C) *ᵥ
      (fun y => X.stoppedSum α (StoppingRule.firstExit C) f y) = f := by
    intro f
    rw [hMfun]
    funext y
    have hS := X.stoppedSum_firstExit hα0 hα1 C f y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hS, hQ]
    ring
  have hinv : ∀ f : S → ℝ, (1 - α • X.restrictTo C)⁻¹ *ᵥ f =
      fun y => X.stoppedSum α (StoppingRule.firstExit C) f y := by
    intro f
    have hMU := key f
    calc (1 - α • X.restrictTo C)⁻¹ *ᵥ f
        = (1 - α • X.restrictTo C)⁻¹ *ᵥ ((1 - α • X.restrictTo C) *ᵥ
          (fun y => X.stoppedSum α (StoppingRule.firstExit C) f y)) := by
          rw [hMU]
      _ = ((1 - α • X.restrictTo C)⁻¹ * (1 - α • X.restrictTo C)) *ᵥ
          (fun y => X.stoppedSum α (StoppingRule.firstExit C) f y) :=
          Matrix.mulVec_mulVec _ _ _
      _ = fun y => X.stoppedSum α (StoppingRule.firstExit C) f y := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hratio := X.ratio_firstExit_eq_gittinsIndex hα0 hα1 x
  have e1 : ((1 - α • X.restrictTo C)⁻¹ *ᵥ X.r) x =
      X.stoppedSum α (StoppingRule.firstExit C) X.r x := congrFun (hinv X.r) x
  have e2 : ((1 - α • X.restrictTo C)⁻¹ *ᵥ fun _ => 1) x =
      X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x :=
    congrFun (hinv (fun _ => 1)) x
  calc X.gittinsIndex α x
      = X.stoppedSum α (StoppingRule.firstExit C) X.r x /
        X.stoppedSum α (StoppingRule.firstExit C) (fun _ => 1) x := hratio.symm
    _ = ((1 - α • X.restrictTo C)⁻¹ *ᵥ X.r) x /
        ((1 - α • X.restrictTo C)⁻¹ *ᵥ fun _ => 1) x := by
        rw [← e1, ← e2]

end FirstExit

private theorem gittins_s5a_x_abs_min_le (a b : ℝ) : |min a b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    linarith [abs_nonneg b]
  · rw [min_eq_right h]
    linarith [abs_nonneg a]

private theorem gittins_s5a_x_abs_reward_sub_min_le (g : S → ℝ) (L : ℝ) (t : ℕ)
    (h : History S Unit t) :
    |X.r (History.last t h) - min L (prevailingCharge g t h)| ≤
      (∑ s, |X.r s|) + (|L| + ∑ s, |g s|) := by
  have hPbound : ∀ (t : ℕ) (h : History S Unit t),
      |prevailingCharge g t h| ≤ ∑ s, |g s| := by
    intro t h
    induction t with
    | zero =>
      simp only [prevailingCharge, History.last]
      exact Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ _)
    | succ t ih =>
      simp only [prevailingCharge]
      rcases le_total (prevailingCharge g t h.1) (g (History.last (t + 1) h)) with hle | hle
      · rw [min_eq_left hle]
        exact ih h.1
      · rw [min_eq_right hle]
        exact Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ _)
  have hP := hPbound t h
  have hr : |X.r (History.last t h)| ≤ ∑ s, |X.r s| :=
    Finset.single_le_sum (fun s _ => abs_nonneg (X.r s)) (Finset.mem_univ _)
  have hmin : |min L (prevailingCharge g t h)| ≤ |L| + ∑ s, |g s| :=
    calc |min L (prevailingCharge g t h)|
        ≤ |L| + |prevailingCharge g t h| := gittins_s5a_x_abs_min_le L _
      _ ≤ |L| + ∑ s, |g s| := by linarith [hP]
  calc |X.r (History.last t h) - min L (prevailingCharge g t h)|
      ≤ |X.r (History.last t h)| + |min L (prevailingCharge g t h)| := abs_sub _ _
    _ ≤ (∑ s, |X.r s|) + (|L| + ∑ s, |g s|) := by linarith [hr, hmin]

private theorem gittins_s5a_prevailingCharge_cons {S' : Type} (g : S' → ℝ) (y : S') (t : ℕ)
    (h : History S' Unit t) :
    prevailingCharge g (t + 1) (History.cons y t h) = min (g y) (prevailingCharge g t h) := by
  induction t with
  | zero =>
    simp only [History.cons, prevailingCharge, History.last]
  | succ t ih =>
    have hcons : History.cons y (t + 1) h = (History.cons y t h.1, (), h.2.2) := by
      simp only [History.cons]
    have hexpand : prevailingCharge g (t + 1 + 1) (History.cons y (t + 1) h) =
        min (prevailingCharge g (t + 1) (History.cons y (t + 1) h).1)
          (g (History.last (t + 1 + 1) (History.cons y (t + 1) h))) := by
      rfl
    have hlast2 : History.last (t + 1 + 1) (History.cons y t h.1, (), h.2.2) =
        History.last (t + 1) h := by
      rw [← hcons]
      exact gittins_ka_last_cons y (t + 1) h
    rw [hexpand, hcons]
    simp only []
    rw [ih, hlast2]
    simp only [prevailingCharge, min_assoc]

private theorem gittins_s5a_tsum_step (hα0 : 0 ≤ α) (hα1 : α < 1) (g : S → ℝ) (ℓ : ℝ) (y : S) :
    ∑' t : ℕ, α ^ t * X.expect y t
        (fun h => X.r (History.last t h) - min ℓ (prevailingCharge g t h)) =
      X.r y - min ℓ (g y) + α * ∑ z, X.P y z * ∑' t : ℕ, α ^ t * X.expect z t
        (fun h => X.r (History.last t h) - min (min ℓ (g y)) (prevailingCharge g t h)) := by
  have hFG : ∀ (t : ℕ) (h : History S Unit t),
      X.r (History.last (t + 1) (History.cons y t h)) -
          min ℓ (prevailingCharge g (t + 1) (History.cons y t h)) =
        X.r (History.last t h) - min (min ℓ (g y)) (prevailingCharge g t h) := by
    intro t h
    rw [gittins_ka_last_cons, gittins_s5a_prevailingCharge_cons, min_assoc]
  have hsumF : Summable (fun t : ℕ => α ^ t * X.expect y t
      (fun h => X.r (History.last t h) - min ℓ (prevailingCharge g t h))) :=
    (gittins_ka_tsum_expect X hα0 hα1 _
      (fun t h => gittins_s5a_x_abs_reward_sub_min_le X g ℓ t h) y).1
  have hsplit := hsumF.tsum_eq_zero_add
  have hhead : α ^ 0 * X.expect y 0
      (fun h => X.r (History.last 0 h) - min ℓ (prevailingCharge g 0 h)) =
      X.r y - min ℓ (g y) := by
    simp only [pow_zero, one_mul, gittins_ka_expect_zero, History.last, prevailingCharge]
  have htail : ∀ i : ℕ, α ^ (i + 1) * X.expect y (i + 1)
      (fun h => X.r (History.last (i + 1) h) - min ℓ (prevailingCharge g (i + 1) h)) =
      α * ∑ z, X.P y z * (α ^ i * X.expect z i
        (fun h => X.r (History.last i h) - min (min ℓ (g y)) (prevailingCharge g i h))) := by
    intro i
    simp only [expect_succ, hFG, pow_succ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hSummG : ∀ z : S, Summable (fun t : ℕ => α ^ t * X.expect z t
      (fun h => X.r (History.last t h) - min (min ℓ (g y)) (prevailingCharge g t h))) :=
    fun z => (gittins_ka_tsum_expect X hα0 hα1 _
      (fun t h => gittins_s5a_x_abs_reward_sub_min_le X g (min ℓ (g y)) t h) z).1
  have hSummGP : ∀ z : S, Summable (fun i : ℕ => X.P y z * (α ^ i * X.expect z i
      (fun h => X.r (History.last i h) - min (min ℓ (g y)) (prevailingCharge g i h)))) :=
    fun z => (hSummG z).mul_left _
  have hSummGPA : ∀ z : S, Summable (fun i : ℕ => α * (X.P y z * (α ^ i * X.expect z i
      (fun h => X.r (History.last i h) - min (min ℓ (g y)) (prevailingCharge g i h))))) :=
    fun z => (hSummGP z).mul_left _
  have hexch : (∑' i : ℕ, ∑ z, α * (X.P y z * (α ^ i * X.expect z i
      (fun h => X.r (History.last i h) - min (min ℓ (g y)) (prevailingCharge g i h))))) =
      ∑ z, ∑' i : ℕ, α * (X.P y z * (α ^ i * X.expect z i
        (fun h => X.r (History.last i h) - min (min ℓ (g y)) (prevailingCharge g i h)))) :=
    Summable.tsum_finsetSum (s := Finset.univ) (fun z _ => hSummGPA z)
  simp only [hsplit, hhead, htail]
  congr 1
  simp only [Finset.mul_sum, hexch]
  apply Finset.sum_congr rfl
  intro z _
  rw [(hSummGP z).tsum_mul_left _, (hSummG z).tsum_mul_left _]

private noncomputable def gittins_s5b_x_mu (α : ℝ) (y z : S) : S :=
  if X.gittinsIndex α y < X.gittinsIndex α z then y else z

private theorem gittins_s5b_x_mu_of_lt (α : ℝ) (y z : S)
    (h : X.gittinsIndex α y < X.gittinsIndex α z) :
    X.gittins_s5b_x_mu α y z = y := by
  unfold gittins_s5b_x_mu
  simp [h]

private theorem gittins_s5b_x_mu_of_ge (α : ℝ) (y z : S)
    (h : ¬ X.gittinsIndex α y < X.gittinsIndex α z) :
    X.gittins_s5b_x_mu α y z = z := by
  unfold gittins_s5b_x_mu
  simp [h]

private theorem gittins_s5b_x_mu_spec (α : ℝ) (y z : S) :
    X.gittinsIndex α (X.gittins_s5b_x_mu α y z) =
      min (X.gittinsIndex α z) (X.gittinsIndex α y) := by
  by_cases h : X.gittinsIndex α y < X.gittinsIndex α z
  · rw [X.gittins_s5b_x_mu_of_lt α y z h, min_eq_right (le_of_lt h)]
  · rw [X.gittins_s5b_x_mu_of_ge α y z h, min_eq_left (not_lt.mp h)]

private noncomputable def gittins_s5b_x_Phi (α : ℝ) (y z : S) : ℝ :=
  ∑' t : ℕ, α ^ t * X.expect y t
    (fun h => X.r (History.last t h) - min (X.gittinsIndex α z)
      (prevailingCharge (X.gittinsIndex α) t h))

private noncomputable def gittins_s5b_x_Psi (α : ℝ) (y z : S) : ℝ :=
  X.retirementValue α (X.gittinsIndex α z) y

private theorem gittins_s5b_x_expect_congr (y : S) (t : ℕ)
    {F G : History S Unit t → ℝ} (h : ∀ h, F h = G h) :
    X.expect y t F = X.expect y t G := by
  unfold MarkovArm.expect
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [h h']

private theorem gittins_s5b_x_expect_sub (x : S) (t : ℕ)
    {F G : History S Unit t → ℝ} :
    X.expect x t (fun h => F h - G h) =
      X.expect x t F - X.expect x t G := by
  unfold MarkovArm.expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact mul_sub _ _ _

private theorem gittins_s5b_x_Phi_eq (hα0 : 0 ≤ α) (hα1 : α < 1) (y z : S) :
    X.gittins_s5b_x_Phi α y z =
      X.r y - min (X.gittinsIndex α z) (X.gittinsIndex α y) +
        α * ∑ w, X.P y w * X.gittins_s5b_x_Phi α w (X.gittins_s5b_x_mu α y z) := by
  have hpt : ∀ (t : ℕ) (h : History S Unit t),
      X.r (History.last t h) - min (min (X.gittinsIndex α z) (X.gittinsIndex α y))
        (prevailingCharge (X.gittinsIndex α) t h) =
      X.r (History.last t h) - min (X.gittinsIndex α (X.gittins_s5b_x_mu α y z))
        (prevailingCharge (X.gittinsIndex α) t h) := by
    intro t h
    rw [X.gittins_s5b_x_mu_spec]
  unfold gittins_s5b_x_Phi
  rw [X.gittins_s5a_tsum_step hα0 hα1 (X.gittinsIndex α) (X.gittinsIndex α z) y]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hterm : ∀ t : ℕ, α ^ t * X.expect w t
      (fun h => X.r (History.last t h) - min (min (X.gittinsIndex α z)
        (X.gittinsIndex α y)) (prevailingCharge (X.gittinsIndex α) t h)) =
      α ^ t * X.expect w t
      (fun h => X.r (History.last t h) - min (X.gittinsIndex α
        (X.gittins_s5b_x_mu α y z)) (prevailingCharge (X.gittinsIndex α) t h)) := by
    intro t
    congr 1
    exact X.gittins_s5b_x_expect_congr w t (fun h => hpt t h)
  congr 1
  exact tsum_congr hterm

private theorem gittins_s5b_x_Psi_eq (hα0 : 0 ≤ α) (hα1 : α < 1) (y z : S) :
    X.gittins_s5b_x_Psi α y z =
      X.r y - min (X.gittinsIndex α z) (X.gittinsIndex α y) +
        α * ∑ w, X.P y w * X.gittins_s5b_x_Psi α w (X.gittins_s5b_x_mu α y z) := by
  unfold gittins_s5b_x_Psi
  by_cases h : X.gittinsIndex α y < X.gittinsIndex α z
  · rw [X.gittins_s5b_x_mu_of_lt α y z h, min_eq_right (le_of_lt h)]
    have h1 : X.retirementValue α (X.gittinsIndex α y) y =
        X.r y - X.gittinsIndex α y +
          α * ∑ w, X.P y w * X.retirementValue α (X.gittinsIndex α y) w :=
      X.retirementValue_eq_of_le_gittinsIndex hα0 hα1
        (le_rfl : X.gittinsIndex α y ≤ X.gittinsIndex α y)
    have h0 : X.retirementValue α (X.gittinsIndex α y) y = 0 :=
      (X.retirementValue_eq_zero_iff hα0 hα1 _ _).mpr
        (le_rfl : X.gittinsIndex α y ≤ X.gittinsIndex α y)
    have h0' : X.retirementValue α (X.gittinsIndex α z) y = 0 :=
      (X.retirementValue_eq_zero_iff hα0 hα1 _ _).mpr (le_of_lt h)
    rw [h0']
    rw [← h1, h0]
  · rw [X.gittins_s5b_x_mu_of_ge α y z h, min_eq_left (not_lt.mp h)]
    exact X.retirementValue_eq_of_le_gittinsIndex hα0 hα1 (not_lt.mp h)

private theorem gittins_s5b_x_Phi_eq_Psi (hα0 : 0 ≤ α) (hα1 : α < 1) (y z : S) :
    X.gittins_s5b_x_Phi α y z = X.gittins_s5b_x_Psi α y z := by
  have hD : ∀ y z : S, X.gittins_s5b_x_Phi α y z - X.gittins_s5b_x_Psi α y z =
      α * ∑ w, X.P y w * (X.gittins_s5b_x_Phi α w (X.gittins_s5b_x_mu α y z) -
        X.gittins_s5b_x_Psi α w (X.gittins_s5b_x_mu α y z)) := by
    intro y z
    rw [X.gittins_s5b_x_Phi_eq hα0 hα1 y z, X.gittins_s5b_x_Psi_eq hα0 hα1 y z]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hP : ∀ y w : S, 0 ≤ X.P y w :=
    fun y w => (Matrix.mem_rowStochastic.mp X.P_mem).1 y w
  have habs : ∀ y z : S,
      |X.gittins_s5b_x_Phi α y z - X.gittins_s5b_x_Psi α y z| ≤
      α * ∑ w, X.P y w * |X.gittins_s5b_x_Phi α w (X.gittins_s5b_x_mu α y z) -
        X.gittins_s5b_x_Psi α w (X.gittins_s5b_x_mu α y z)| := by
    intro y z
    rw [hD y z, abs_mul, abs_of_nonneg hα0]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun w _ => ?_
    rw [abs_mul, abs_of_nonneg (hP y w)]
  have hzero := X.gittins_kc_eq_zero_of_abs_le hα0 hα1 _ _ habs y z
  exact sub_eq_zero.mp hzero

private theorem gittins_s5b_x_exists_max (α : ℝ) (x : S) :
    ∃ zstar, ∀ y, X.gittinsIndex α y ≤ X.gittinsIndex α zstar :=
  @Finite.exists_max S ℝ inferInstance ⟨x⟩ inferInstance (X.gittinsIndex α)

/-- **Prevailing-charge identity.** For a discount `0 ≤ α < 1` and the arm played forever,
the expected discounted reward equals the expected discounted prevailing charge of the index
(Part 1 of the proof of Theorem 35.9, where equality holds for the index policy, here for a
single arm). -/
theorem tsum_expect_reward_eq_tsum_expect_prevailingCharge (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x : S) :
    ∑' t : ℕ, α ^ t * X.expect x t (fun h => X.r (History.last t h)) =
      ∑' t : ℕ, α ^ t * X.expect x t (prevailingCharge (X.gittinsIndex α) t) := by
  obtain ⟨zstar, hzstar⟩ := X.gittins_s5b_x_exists_max α x
  have hPhiPsi := X.gittins_s5b_x_Phi_eq_Psi hα0 hα1 x zstar
  have hPsi0 : X.gittins_s5b_x_Psi α x zstar = 0 := by
    unfold gittins_s5b_x_Psi
    exact (X.retirementValue_eq_zero_iff hα0 hα1 _ _).mpr (hzstar x)
  have hPhi0 : X.gittins_s5b_x_Phi α x zstar = 0 := hPhiPsi.trans hPsi0
  have hle : ∀ (t : ℕ) (h : History S Unit t),
      prevailingCharge (X.gittinsIndex α) t h ≤
        X.gittinsIndex α (History.last t h) := by
    intro t
    induction t with
    | zero => intro h; exact le_rfl
    | succ t _ => intro h; exact min_le_right _ _
  have hmin : ∀ (t : ℕ) (h : History S Unit t),
      min (X.gittinsIndex α zstar) (prevailingCharge (X.gittinsIndex α) t h) =
        prevailingCharge (X.gittinsIndex α) t h := by
    intro t h
    exact min_eq_right (le_trans (hle t h) (hzstar _))
  have hexp : ∀ t : ℕ, X.expect x t
      (fun h => X.r (History.last t h) - min (X.gittinsIndex α zstar)
        (prevailingCharge (X.gittinsIndex α) t h)) =
      X.expect x t (fun h => X.r (History.last t h)) -
        X.expect x t (prevailingCharge (X.gittinsIndex α) t) := by
    intro t
    have e1 : X.expect x t
        (fun h => X.r (History.last t h) - min (X.gittinsIndex α zstar)
          (prevailingCharge (X.gittinsIndex α) t h)) =
        X.expect x t (fun h => X.r (History.last t h) -
          prevailingCharge (X.gittinsIndex α) t h) :=
      X.gittins_s5b_x_expect_congr x t (fun h => by rw [hmin t h])
    rw [e1]
    exact X.gittins_s5b_x_expect_sub x t
  have hA : Summable fun t : ℕ => α ^ t * X.expect x t
      fun h => X.r (History.last t h) :=
    (X.gittins_ka_tsum_expect hα0 hα1 (fun t h => X.r (History.last t h))
      (fun t h => Finset.single_le_sum (f := fun s => |X.r s|)
        (fun s _ => abs_nonneg _) (Finset.mem_univ _)) x).1
  have habsG : ∀ (t : ℕ) (h : History S Unit t),
      |prevailingCharge (X.gittinsIndex α) t h| ≤
        ∑ s, |X.gittinsIndex α s| := by
    intro t
    induction t with
    | zero =>
      intro h
      exact Finset.single_le_sum (f := fun s => |X.gittinsIndex α s|)
        (fun s _ => abs_nonneg _) (Finset.mem_univ _)
    | succ t ih =>
      intro h
      have hunfold : prevailingCharge (X.gittinsIndex α) (t + 1) h =
          min (prevailingCharge (X.gittinsIndex α) t h.1)
            (X.gittinsIndex α (History.last (t + 1) h)) := rfl
      rw [hunfold]
      rcases min_choice (prevailingCharge (X.gittinsIndex α) t h.1)
        (X.gittinsIndex α (History.last (t + 1) h)) with hcase | hcase
      · rw [hcase]
        exact ih h.1
      · rw [hcase]
        exact Finset.single_le_sum (f := fun s => |X.gittinsIndex α s|)
          (fun s _ => abs_nonneg _) (Finset.mem_univ _)
  have hB : Summable fun t : ℕ => α ^ t * X.expect x t
      (prevailingCharge (X.gittinsIndex α) t) :=
    (X.gittins_ka_tsum_expect hα0 hα1
      (fun t h => prevailingCharge (X.gittinsIndex α) t h) habsG x).1
  have hterm : ∀ t : ℕ, α ^ t * X.expect x t
      (fun h => X.r (History.last t h) - min (X.gittinsIndex α zstar)
        (prevailingCharge (X.gittinsIndex α) t h)) =
      (α ^ t * X.expect x t fun h => X.r (History.last t h)) -
        α ^ t * X.expect x t (prevailingCharge (X.gittinsIndex α) t) := by
    intro t
    rw [hexp t]
    ring
  have hPhi0' : (∑' t : ℕ, ((α ^ t * X.expect x t fun h => X.r (History.last t h)) -
      α ^ t * X.expect x t (prevailingCharge (X.gittinsIndex α) t))) = 0 := by
    unfold gittins_s5b_x_Phi at hPhi0
    rw [tsum_congr hterm] at hPhi0
    exact hPhi0
  have hsub := hA.tsum_sub hB
  have h0 : (∑' t : ℕ, α ^ t * X.expect x t fun h => X.r (History.last t h)) -
      (∑' t : ℕ, α ^ t * X.expect x t
        (prevailingCharge (X.gittinsIndex α) t)) = 0 :=
    hsub.symm.trans hPhi0'
  exact sub_eq_zero.mp h0

end MarkovArm

end Cslib.Algorithms.Lean.MarkovDecision
