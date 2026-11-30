/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.Reachability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section

namespace ControlTheory.Hybrid

open Set

private abbrev X := EuclideanSpace ℝ (Fin 1)

private def v : X := EuclideanSpace.single 0 1

private def bounded (a b : ℝ) (h : a ≤ b) (includeStop : Prop) : TimeInterval where
  start := a
  stop := (b : WithTop ℝ)
  rightClosed := includeStop
  start_le_stop := WithTop.coe_le_coe.mpr h
  stop_ne_top := fun _ ↦ WithTop.coe_ne_top

private def testInterval (includeStop : Prop) (i : ℕ) : TimeInterval :=
  if i = 0 then bounded 0 1 (by norm_num) True
  else if i = 1 then bounded 1 1 le_rfl True else bounded 1 2 (by norm_num) includeStop

private def testTime (includeStop : Prop) : TimeSet ((2 : ℕ) : WithTop ℕ) where
  interval i := testInterval includeStop i.val
  joins i hi := by
    have hi' : i.val + 1 ≤ 2 := WithTop.coe_le_coe.mp hi
    have h : i.val = 0 ∨ i.val = 1 := by omega
    rcases h with h | h <;> simp [testInterval, bounded, h]

private def offset (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 10 else -1

private def testTrace (includeStop : Prop) : Trajectory ℕ 1 ((2 : ℕ) : WithTop ℕ) where
  time := testTime includeStop
  mode i _ := i.val
  state i t := (t + offset i.val) • v

private def model : Automaton ℕ 1 where
  field _ _ := v
  locallyLipschitz _ := LocallyLipschitz.const v
  init := {(0, 0)}
  domain q := if q = 1 then ∅ else {x | x 0 < 1}
  edges := {e | e.2 = e.1 + 1}
  guard e := if e.val.1 = 0 then {v} else {(11 : ℝ) • v}
  reset e x := {y | y 0 = x 0 + (if e.val.1 = 0 then 10 else -11) ∨ y 0 = 99}

private theorem v_apply : v 0 = 1 := by simp [v]

-- Hand calculation: x = t, x = t + 10, x = t - 1, so the two jumps at t = 1 are
-- from 1 to 11 and from 11 to 0. The middle segment has an empty domain.
private theorem testTrace_exec (includeStop : Prop) :
    model.IsExecution (testTrace includeStop) := by
  refine {
    start_mem := ?_
    initial := ?_
    jump := ?_
    mode_eq := fun _ _ _ ↦ rfl
    flow := ?_
    domain_mem := ?_ }
  · intro i
    have hi : i.val ≤ 2 := WithTop.coe_le_coe.mp i.property
    obtain h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    · apply (TimeInterval.mem_times_iff _ _).mpr
      exact ⟨le_rfl, Or.inl (by simp [testTrace, testTime, testInterval, bounded, h])⟩
    · have hc : (testTime includeStop |>.interval i).rightClosed := by
        simp [testTime, testInterval, bounded, h]
      have hb : (testTime includeStop |>.interval i).stop = ((1 : ℝ) : WithTop ℝ) := by
        simp [testTime, testInterval, bounded, h]
      change (testTime includeStop |>.interval i).start ∈ (testTime includeStop |>.interval i).times
      rw [TimeInterval.times_eq_Icc _ hc hb]
      simp [testTime, testInterval, bounded, h]
    · apply (TimeInterval.mem_times_iff _ _).mpr
      exact ⟨le_rfl, Or.inl (by norm_num [testTrace, testTime, testInterval, bounded, h])⟩
  · simp [testTrace, testTime, testInterval, bounded, model, offset]
  · intro i hi
    have hi' : i.val + 1 ≤ 2 := WithTop.coe_le_coe.mp hi
    have h : i.val = 0 ∨ i.val = 1 := by omega
    refine ⟨rfl, ?_, ?_⟩ <;> rcases h with h | h <;>
      norm_num [testTrace, testTime, testInterval, bounded, offset, h]
    · change v ∈ ({v} : Set X)
      simp
    · change (11 : ℝ) • v ∈ ({(11 : ℝ) • v} : Set X)
      simp
    · change (11 : ℝ) • v ∈ {y : X | y 0 = v 0 + 10 ∨ y 0 = 99}
      norm_num [v_apply]
    · change (0 : X) ∈ {y : X | y 0 = ((11 : ℝ) • v) 0 + -11 ∨ y 0 = 99}
      simp [v_apply]
  · intro i t _
    have hd : HasDerivAt (fun s : ℝ ↦ s + offset i.val) 1 t :=
      HasDerivAt.add_const (offset i.val) (hasDerivAt_id' t)
    simpa [testTrace, model] using (hd.smul_const v).hasDerivWithinAt
  · intro i t hstart ht
    have hi : i.val ≤ 2 := WithTop.coe_le_coe.mp i.property
    obtain h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    · simpa [testTrace, testTime, testInterval, bounded, model, offset, h, v_apply] using ht
    · have hlt : t < 1 := by simpa [testTrace, testTime, testInterval, bounded, h] using ht
      have hle : 1 ≤ t := by simpa [testTrace, testTime, testInterval, bounded, h] using hstart
      exact (not_lt_of_ge hle hlt).elim
    · have ht' : (t : WithTop ℝ) < ((2 : ℝ) : WithTop ℝ) := by
        simpa [testTrace, testTime, testInterval, bounded, h] using ht
      have hlt := WithTop.coe_lt_coe.mp ht'
      simp [testTrace, model, offset, h, v_apply]
      linarith

-- The last value is 1, not the value 0 at the last segment's start, nor 11
-- at the intermediate singleton. The endpoint 1 violates the domain of mode 2.
private theorem testTrace_final : model.HasFinalState (testTrace True) (2, v) := by
  refine { execution := testTrace_exec True, endsAt := .atLast 2 rfl 2 ?_ rfl ?_ }
  · simp [testTrace, testTime, testInterval, bounded]
  · norm_num [testTrace, offset]

example : model.IsFiniteExecution (testTrace True) := testTrace_final.isFiniteExecution

-- A public-API client: the computed endpoint is reachable.
example : (2, v) ∈ model.reachable := testTrace_final.mem_reachable

example : ¬ model.HasFinalState (testTrace True) (2, (0 : X)) := by
  intro h
  obtain ⟨k, hk, t, _, ht, hs⟩ := h.endsAt
  have hk' : k = 2 := WithTop.coe_eq_coe.mp hk
  have ht' : t = 2 := by simpa [testTrace, testTime, testInterval, bounded, hk'] using ht
  have hv : v = 0 := by
    norm_num [testTrace, offset, hk', ht'] at hs
    exact hs
  have := congrArg (fun x : X ↦ x 0) hv
  norm_num [v_apply] at this

-- Merely dropping the last endpoint preserves the execution but removes its final state.
example : model.IsExecution (testTrace False) := testTrace_exec False

private theorem testTrace_noFinal (s : ℕ × X) : ¬ model.HasFinalState (testTrace False) s := by
  intro h
  obtain ⟨k, hk, _, hc, _, _⟩ := h.endsAt
  have hk' : k = 2 := WithTop.coe_eq_coe.mp hk
  simp [testTrace, testTime, testInterval, bounded, hk'] at hc

example : ¬ model.IsFiniteExecution (testTrace False) := by
  intro h
  obtain ⟨s, hs⟩ := h.has_finalState
  exact testTrace_noFinal s hs

-- Turning off a guard or reset must prevent the corresponding jump.
example : ¬ ({ model with guard := fun _ ↦ ∅ } : Automaton ℕ 1).IsExecution (testTrace True) := by
  intro h
  obtain ⟨_, hguard, _⟩ := h.jump ⟨0, zero_le⟩ (by decide)
  exact hguard

example : ¬ ({ model with reset := fun _ _ ↦ ∅ } : Automaton ℕ 1).IsExecution (testTrace True) := by
  intro h
  obtain ⟨_, _, hreset⟩ := h.jump ⟨1, by decide⟩ (by decide)
  exact hreset

-- Even if the trajectory and all transition data are valid, it cannot start in an empty
-- initial set. In particular the state that was reachable above is no longer reachable.
example : (2, v) ∉ ({ model with init := ∅ } : Automaton ℕ 1).reachable := by
  intro h
  obtain ⟨_, _, hfinal⟩ := Automaton.exists_finalState_of_mem_reachable h
  exact hfinal.execution.initial

-- Even a valid guard and reset cannot enable a non-edge. The first edge is (0, 1), not (1, 0).
private def reversedEdge : Automaton ℕ 1 :=
  { model with
    edges := {(1, 0)}
    guard := fun _ ↦ univ
    reset := fun _ _ ↦ univ }

example : ¬ reversedEdge.IsExecution (testTrace True) := by
  intro h
  obtain ⟨he, _, _⟩ := h.jump ⟨0, zero_le⟩ (by decide)
  change (0, 1) ∈ ({(1, 0)} : Set (ℕ × ℕ)) at he
  simp at he

-- Leaving the domain at an endpoint is allowed, but leaving it at the beginning
-- of this positive-duration interval is not.
example : ¬ ({ model with domain := fun _ ↦ ∅ } : Automaton ℕ 1).IsExecution (testTrace True) := by
  intro h
  exact h.domain_mem ⟨0, zero_le⟩ 0 le_rfl (WithTop.coe_lt_coe.mpr zero_lt_one)

-- A mode change in the interior does not become legitimate even if it leaves
-- the continuous state, derivative, and both endpoints unchanged.
example : ¬ model.IsExecution
    { testTrace True with mode := fun i t ↦ if t = 1 / 2 then 2 else i.val } := by
  intro h
  have ht : (1 / 2 : ℝ) ∈ ((testTime True).interval ⟨0, zero_le⟩).times := by
    rw [TimeInterval.mem_times_iff]
    exact ⟨by norm_num [testTime, testInterval, bounded],
      Or.inl (WithTop.coe_lt_coe.mpr (by norm_num [testTime, testInterval, bounded]))⟩
  have hm := h.mode_eq ⟨0, zero_le⟩ (1 / 2) ht
  norm_num [testTrace, testTime, testInterval, bounded] at hm

private def stationary : Automaton Unit 1 where
  field _ _ := 0
  locallyLipschitz _ := LocallyLipschitz.const 0
  init := {((), 0)}
  domain _ := univ
  edges := univ
  guard _ := univ
  reset _ _ := univ

private def atZero {N : WithTop ℕ} (τ : TimeSet N) : Trajectory Unit 1 N where
  time := τ
  mode _ _ := ()
  state _ _ := 0

private theorem atZero_exec {N : WithTop ℕ} (τ : TimeSet N)
    (h : ∀ i, (τ.interval i).start ∈ (τ.interval i).times) :
    stationary.IsExecution (atZero τ) where
  start_mem := h
  initial := rfl
  jump _ _ := ⟨mem_univ _, mem_univ _, mem_univ _⟩
  mode_eq _ _ _ := rfl
  flow _ _ _ := hasDerivWithinAt_const _ _ _
  domain_mem _ _ _ _ := mem_univ _

private def infiniteTime : TimeSet ⊤ where
  interval _ := bounded 0 0 le_rfl True
  joins _ _ := ⟨trivial, rfl⟩

-- A Zeno execution with infinitely many jumps at time zero has no last index.
example : stationary.IsExecution (atZero infiniteTime) := by
  apply atZero_exec
  intro i
  exact (TimeInterval.mem_times_iff _ _).mpr ⟨le_rfl, Or.inr ⟨trivial, rfl⟩⟩

example (s : Unit × X) : ¬ stationary.HasFinalState (atZero infiniteTime) s := by
  intro h
  obtain ⟨k, hk, _, _, _, _⟩ := h.endsAt
  exact WithTop.coe_ne_top hk

private def ray : TimeSet 0 where
  interval _ := ⟨0, ⊤, False, le_top, False.elim⟩
  joins i hi := by
    have : i.val + 1 ≤ 0 := WithTop.coe_le_zero.mp hi
    omega

example : stationary.IsExecution (atZero ray) := by
  apply atZero_exec
  intro i
  rw [TimeInterval.times_eq_Ici _ rfl]
  exact self_mem_Ici

private def rayTrace : Trajectory Unit 1 0 := { atZero ray with state := fun _ t ↦ t • v }

private theorem ray_slope (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t • v) v t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const v

-- A curve of slope 1 cannot be an execution of the zero vector field.
example : ¬ stationary.IsExecution rayTrace := by
  intro h
  let i : {i : ℕ // (i : WithTop ℕ) ≤ 0} := ⟨0, le_rfl⟩
  have hmem : (0 : ℝ) ∈ (ray.interval i).times := by
    rw [TimeInterval.times_eq_Ici _ rfl]
    exact self_mem_Ici
  have hzero : HasDerivWithinAt (fun t : ℝ ↦ t • v) 0 (ray.interval i).times 0 := h.flow i 0 hmem
  rw [TimeInterval.times_eq_Ici _ rfl] at hzero
  have hv0 : v = 0 :=
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ (ray_slope 0).hasDerivWithinAt hzero
  have := congrArg (fun x : X ↦ x 0) hv0
  norm_num [v_apply] at this

private def drifting : Automaton Unit 1 :=
  { stationary with
    field := fun _ _ ↦ v
    locallyLipschitz := fun _ ↦ LocallyLipschitz.const v }

-- The same curve, on the same ray, is an execution with field v and no domain restriction.
example : drifting.IsExecution rayTrace where
  start_mem i := by
    change (0 : ℝ) ∈ (ray.interval i).times
    rw [TimeInterval.times_eq_Ici _ rfl]
    exact self_mem_Ici
  initial := by simp [drifting, stationary, rayTrace, atZero, ray]
  jump i hi := by
    have : i.val + 1 ≤ 0 := WithTop.coe_le_zero.mp hi
    omega
  mode_eq _ _ _ := rfl
  flow _ t _ := (ray_slope t).hasDerivWithinAt
  domain_mem _ _ _ _ := mem_univ _

-- With the narrower domain, x(0) is allowed but x(1) = v is not. The ray includes t = 1,
-- so checking its domain only at the start would wrongly accept this trace.
private def boundedDrift : Automaton Unit 1 :=
  { drifting with domain := fun _ ↦ {x | x 0 < 1} }

example : rayTrace.state ⟨0, le_rfl⟩ 0 ∈ boundedDrift.domain () := by
  norm_num [boundedDrift, rayTrace]

example : ¬ boundedDrift.IsExecution rayTrace := by
  intro h
  have hdom := h.domain_mem ⟨0, le_rfl⟩ 1 zero_le_one (WithTop.coe_lt_top _)
  norm_num [boundedDrift, rayTrace, v_apply] at hdom

private def emptyTime : TimeSet 0 where
  interval _ := bounded 0 0 le_rfl False
  joins i hi := by
    have : i.val + 1 ≤ 0 := WithTop.coe_le_zero.mp hi
    omega

-- The putative first state of an empty half-open interval is not in its time set.
example : ¬ stationary.IsExecution (atZero emptyTime) := by
  intro h
  have hs := h.start_mem ⟨0, le_rfl⟩
  rw [TimeInterval.times_eq_Ico _ (fun hfalse : False ↦ hfalse) (b := 0) rfl] at hs
  exact (lt_irrefl (0 : ℝ)) hs.2

end ControlTheory.Hybrid
