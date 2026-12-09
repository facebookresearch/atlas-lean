/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CausalTrace
import Mathlib.Tactic.NormNum

/-!
# Tests for causal traces

On one state and the actions `true` and `false`, with the target and the behaviour policies both
the point mass at `true`:

* the product of a trace is `1` for `t = 0` and the coefficient `c_1(a_1, h_1)` for `t = 1`;
* the zero trace is admissible; the constant trace `1` is admissible with equality
  `μ(true) c_s = π(true)`; the constant trace `2` is not; a trace with the value `100` at `false`,
  of behaviour probability `0`, and `1` at `true` is admissible, as admissibility imposes nothing
  where the behaviour probability is `0`;
* a constant trace is Markovian, and the trace that is `1` at `s = 1` and `0` afterwards is not;
* the policy that forces the action `false` at time `0` and then draws from the behaviour policy
  gives mass `1` to the history `(x₀, false, x₁)`, an action at time `0`, and mass `0` to a history
  with the action `false` at time `1`; two traces that differ only at `false` have the same
  expectations of their products under its law.

Negative controls for the hypotheses of the last two results: the same policy gives mass `1` to the
action `true`, of probability `1` under it, at time `1`; under a policy that takes `false` at every
time, and so does not draw from the behaviour policy at time `1`, the traces `1` and `falseHundred`
have the expectations `1` and `100` of their products at `t = 1`; and the traces `1` and `2`, which
differ at `true`, where the behaviour probability is positive, have the expectations `1` and `2`.

Causal traces need neither finite nor nonempty sets: there is one on the states and actions `ℕ`,
Markovian and admissible; one on an empty set of actions, Markovian (admissibility there would be
vacuous, as there is no stochastic policy with no action); and one on an empty set of states,
which has no history, admissible for a pair of policies that exists.
-/

namespace CSLibExtTest.Algorithms.Lean.MarkovDecision.CausalTrace

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-- The policy that takes the action `true` with probability one in every state. -/
noncomputable def onlyTrue : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ ↦ true

theorem onlyTrue_prob (x : Unit) (b : Bool) : onlyTrue.prob x b = if b = true then 1 else 0 := by
  simp [onlyTrue, StochasticPolicy.ofDet_prob]

/-- The constant trace with value `v ≥ 0`. -/
def constTrace (v : ℝ) (hv : 0 ≤ v) : CausalTrace Unit Bool where
  coeff _ _ _ := v
  coeff_nonneg _ _ _ := hv

/-- The trace with the value `100` at the action `false` and `1` at `true`. -/
def falseHundred : CausalTrace Unit Bool where
  coeff _ b _ := if b = true then 1 else 100
  coeff_nonneg _ b _ := by split_ifs <;> norm_num

/-! ## Products -/

/-- The empty product is `1`. -/
example (c : CausalTrace Unit Bool) (a : Bool) : c.traceProd 0 () a = 1 :=
  c.traceProd_zero () a

/-- At `t = 1` the product is the coefficient `c_1(a_1, h_1)`: the initial action `a₀`, in the
history, carries no coefficient of its own. -/
example (c : CausalTrace Unit Bool) (a₀ a₁ : Bool) :
    c.traceProd 1 ((), (a₀, ())) a₁ = c.coeff 1 a₁ ((), (a₀, ())) := by
  rw [CausalTrace.traceProd_succ, CausalTrace.traceProd_zero, one_mul]
  rfl

/-! ## Admissibility -/

/-- The zero trace is admissible for every target and behaviour. -/
example (π μ : StochasticPolicy Unit Bool) : (constTrace 0 le_rfl).IsAdmissible π μ :=
  fun s h b ↦ by simpa [constTrace] using π.prob_nonneg _ b

/-- The constant trace `1` is admissible for `π = μ`, with equality at `true`. -/
example : (constTrace 1 zero_le_one).IsAdmissible onlyTrue onlyTrue := fun s h b ↦ by
  simp [constTrace]

example : onlyTrue.prob () true * (constTrace 1 zero_le_one).coeff 1 true ((), (true, ())) =
    onlyTrue.prob () true := by
  simp [constTrace]

/-- The constant trace `2` is not admissible for `π = μ`. -/
example : ¬ (constTrace 2 zero_le_two).IsAdmissible onlyTrue onlyTrue := fun hc ↦ by
  have := hc 1 ((), (true, ())) true
  simp only [constTrace, onlyTrue_prob] at this
  norm_num at this

/-- Where the behaviour probability is `0` admissibility imposes nothing: the value `100` at
`false` is allowed. -/
example : falseHundred.IsAdmissible onlyTrue onlyTrue := fun s h b ↦ by
  cases b <;> simp [falseHundred, onlyTrue_prob]

/-- The same, through the bound by the ratio of the policies. -/
example : falseHundred.IsAdmissible onlyTrue onlyTrue := by
  rw [CausalTrace.isAdmissible_iff]
  intro s h b hb
  cases b
  · simp [onlyTrue_prob] at hb
  · simp [falseHundred, onlyTrue_prob]

/-! ## Markovian traces -/

/-- A constant trace is Markovian. -/
example (v : ℝ) (hv : 0 ≤ v) : (constTrace v hv).IsMarkovian :=
  ⟨fun _ _ ↦ v, fun _ _ ↦ hv, fun _ _ _ ↦ rfl⟩

/-- The trace that is `1` at time `1` and `0` afterwards. -/
def firstOnly : CausalTrace Unit Bool where
  coeff s _ _ := if (s : ℕ) = 1 then 1 else 0
  coeff_nonneg s _ _ := by split_ifs <;> norm_num

/-- It is not Markovian: the coefficients at times `1` and `2` differ at the same action and last
state. -/
example : ¬ firstOnly.IsMarkovian := fun ⟨f, _, hf⟩ ↦ by
  have h1 := hf 1 true ((), (true, ()))
  have h2 := hf 2 true (((), (true, ())), (true, ()))
  simp only [firstOnly] at h1 h2
  norm_num at h1 h2
  exact absurd (h1.trans h2.symm) one_ne_zero

/-! ## The behaviour law -/

/-- The Markov decision process on one state, with zero rewards. -/
def oneState : MDP Unit Bool ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [oneState]⟩

/-- The policy that forces the action `false` at time `0` and then takes `true`, which is to draw
from `onlyTrue` at every time `s ≥ 1`. -/
noncomputable def forceFalseThenTrue : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) where
  actionLaw
    | 0, _ => PMF.pure false
    | _ + 1, _ => PMF.pure true
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

theorem forceFalseThenTrue_draws (s : ℕ) (hs : 1 ≤ s) (h : History Unit Bool s) (b : Bool) :
    (forceFalseThenTrue.actionLaw s h b).toReal = onlyTrue.prob (History.last s h) b := by
  obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  cases b <;> simp [forceFalseThenTrue, onlyTrue_prob, PMF.pure_apply]

/-- At time `0` the action is not drawn from the behaviour policy: the forced action `false` has
mass `1`. -/
example : (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 1
    ((), (false, ()))).toReal = 1 := by
  rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply]
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, forceFalseThenTrue,
    oneState]

/-- At time `1` the action `false`, of probability `0` under the policy, has mass `0`. -/
example : HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 2
    (((), (false, ())), (false, ())) = 0 :=
  HistoryPolicy.law_apply_eq_zero_of_actionLaw_eq_zero oneState oneState_stochastic
    forceFalseThenTrue () _ false () (by simp [forceFalseThenTrue, PMF.pure_apply])

/-- The traces `1` and `falseHundred` differ only at `false`, where the behaviour probability is
`0`, so their products have the same expectations under the law of `forceFalseThenTrue`. -/
example (t : ℕ) (g : History Unit Bool (t + 1) → ℝ) :
    ∑ q : History Unit Bool (t + 1),
        (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () (t + 1) q).toReal *
          (constTrace 1 zero_le_one).traceProd t q.1 q.2.1 * g q =
      ∑ q : History Unit Bool (t + 1),
        (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () (t + 1) q).toReal *
          falseHundred.traceProd t q.1 q.2.1 * g q :=
  CausalTrace.sum_law_mul_traceProd_congr oneState oneState_stochastic () forceFalseThenTrue_draws
    (fun s h b hb ↦ by cases b <;> simp_all [constTrace, falseHundred, onlyTrue_prob]) t g

/-- The products of a causal trace are nonnegative. -/
example (t : ℕ) (h : History Unit Bool t) (a : Bool) : 0 ≤ falseHundred.traceProd t h a :=
  falseHundred.traceProd_nonneg t h a

/-! ## Negative controls for the hypotheses on the behaviour law -/

/-- The hypothesis `p(b | h_t) = 0` is needed: at time `1` the action `true`, of probability `1`
under the policy, has mass `1`. -/
example : (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 2
    (((), (false, ())), (true, ()))).toReal = 1 := by
  rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply_succ,
    HistoryPolicy.law_toReal_apply]
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, forceFalseThenTrue,
    oneState]

/-- The policy that takes `false` at every time, so not drawing from `onlyTrue` at the times
`s ≥ 1`. -/
noncomputable def alwaysFalse : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) where
  actionLaw _ _ := PMF.pure false
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- At time `0` too, an action of probability `0` under the policy has mass `0`: `alwaysFalse`
never takes `true`. -/
example : HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 1 ((), (true, ())) = 0 :=
  HistoryPolicy.law_apply_eq_zero_of_actionLaw_eq_zero oneState oneState_stochastic alwaysFalse () _
    true () (by simp [alwaysFalse, PMF.pure_apply])

/-- `alwaysFalse` gives mass `1` to the action `false`, of behaviour probability `0`, at
time `1`. -/
example : (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2
    (((), (false, ())), (false, ()))).toReal = 1 := by
  rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply_succ,
    HistoryPolicy.law_toReal_apply]
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, alwaysFalse, oneState]

/-- The hypothesis that the policy draws from the behaviour policy at the times `s ≥ 1` is
needed: under `alwaysFalse` the traces `1` and `falseHundred`, which agree at `true`, the only
action of positive behaviour probability, have the expectations `1` and `100` of their products
at `t = 1`, with `g = 1`. -/
example : ∑ q : History Unit Bool 2,
      (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2 q).toReal *
        (constTrace 1 zero_le_one).traceProd 1 q.1 q.2.1 * 1 = 1 ∧
    ∑ q : History Unit Bool 2,
      (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2 q).toReal *
        falseHundred.traceProd 1 q.1 q.2.1 * 1 = 100 := by
  have hsum : ∑ q : History Unit Bool 2,
      (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2 q).toReal = 1 := by
    have h1 := PMF.tsum_coe (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2)
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun q _ ↦ PMF.apply_ne_top _ q), h1, ENNReal.toReal_one]
  have hprod : ∀ (c : CausalTrace Unit Bool) (q : History Unit Bool 2),
      c.traceProd 1 q.1 q.2.1 = c.coeff 1 q.2.1 q.1 := fun c q ↦ by
    rw [CausalTrace.traceProd_succ, CausalTrace.traceProd_zero, one_mul]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [hprod, constTrace, mul_one]
    exact hsum
  · have hterm : ∀ q : History Unit Bool 2,
        (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2 q).toReal *
          falseHundred.traceProd 1 q.1 q.2.1 * 1 =
        (HistoryPolicy.law oneState oneState_stochastic alwaysFalse () 2 q).toReal * 100 := by
      rintro ⟨h, a, y⟩
      cases a
      · have e : falseHundred.traceProd 1 h false = 100 := by
          rw [CausalTrace.traceProd_succ, CausalTrace.traceProd_zero, one_mul]
          simp [falseHundred]
        simp [e]
      · have h0 := HistoryPolicy.law_apply_eq_zero_of_actionLaw_eq_zero oneState oneState_stochastic
          alwaysFalse () h true y (by simp [alwaysFalse, PMF.pure_apply])
        simp [h0]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.sum_mul, hsum, one_mul]

/-- The agreement of the traces where the behaviour probability is positive is needed: the
traces `1` and `2` differ at `true`, and the expectations of their products at `t = 1`, with
`g = 1`, are `1` and `2`. -/
example : ∑ q : History Unit Bool 2,
      (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 2 q).toReal *
        (constTrace 1 zero_le_one).traceProd 1 q.1 q.2.1 * 1 ≠
    ∑ q : History Unit Bool 2,
      (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 2 q).toReal *
        (constTrace 2 zero_le_two).traceProd 1 q.1 q.2.1 * 1 := by
  have hconst : ∀ (v : ℝ) (hv : 0 ≤ v) (q : History Unit Bool 2),
      (constTrace v hv).traceProd 1 q.1 q.2.1 = v := fun v hv q ↦ by
    rw [CausalTrace.traceProd_succ, CausalTrace.traceProd_zero, one_mul]
    rfl
  have hsum : ∑ q : History Unit Bool 2,
      (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 2 q).toReal = 1 := by
    have h1 := PMF.tsum_coe (HistoryPolicy.law oneState oneState_stochastic forceFalseThenTrue () 2)
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun q _ ↦ PMF.apply_ne_top _ q), h1, ENNReal.toReal_one]
  simp only [hconst, mul_one, ← Finset.sum_mul, hsum]
  norm_num

/-! ## Infinite and empty sets of states and actions -/

/-- A causal trace on the states and actions `ℕ`: `c_s(b, h_s) = b`. -/
def actionTrace : CausalTrace ℕ ℕ where
  coeff _ b _ := b
  coeff_nonneg _ b _ := Nat.cast_nonneg b

/-- It is Markovian, with `f(b, x) = b`. -/
example : actionTrace.IsMarkovian :=
  ⟨fun b _ ↦ b, fun b _ ↦ Nat.cast_nonneg b, fun _ _ _ ↦ rfl⟩

/-- The policy on `ℕ` that takes the action `0` in every state. -/
noncomputable def onlyZero : StochasticPolicy ℕ ℕ := StochasticPolicy.ofDet fun _ ↦ 0

/-- It is admissible for `π = μ = onlyZero`, whatever its values at the actions `b ≠ 0`, of
behaviour probability `0`. -/
example : actionTrace.IsAdmissible onlyZero onlyZero := fun s h b ↦ by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [actionTrace, onlyZero, StochasticPolicy.ofDet_prob]
  · simp [onlyZero, StochasticPolicy.ofDet_prob, hb.ne']

/-- On an empty set of actions there is a causal trace, and it is Markovian. (There is no
stochastic policy on an empty set of actions, so admissibility would hold vacuously.) -/
def emptyTrace : CausalTrace Unit Empty where
  coeff _ b _ := b.elim
  coeff_nonneg _ b _ := b.elim

example : emptyTrace.IsMarkovian :=
  ⟨fun b _ ↦ b.elim, fun b _ ↦ b.elim, fun _ b _ ↦ b.elim⟩

/-- On an empty set of states there is no history, since a history starts with a state. -/
theorem history_empty_isEmpty (s : ℕ) : IsEmpty (History Empty Bool s) := by
  induction s with
  | zero => exact inferInstanceAs (IsEmpty Empty)
  | succ s ih => exact ⟨fun h ↦ ih.false h.1⟩

/-- So there is a causal trace on an empty set of states, with no coefficient to give. -/
def noStateTrace : CausalTrace Empty Bool where
  coeff s _ h := ((history_empty_isEmpty s).false h).elim
  coeff_nonneg s _ h := ((history_empty_isEmpty s).false h).elim

/-- Stochastic policies exist on an empty set of states, and the trace is admissible for them. -/
noncomputable def noStatePolicy : StochasticPolicy Empty Bool := fun x ↦ x.elim

example : noStateTrace.IsAdmissible noStatePolicy noStatePolicy :=
  fun s h _ ↦ ((history_empty_isEmpty s).false h).elim

end CSLibExtTest.Algorithms.Lean.MarkovDecision.CausalTrace
