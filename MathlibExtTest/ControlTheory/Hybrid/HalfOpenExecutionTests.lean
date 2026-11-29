/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.HalfOpenExecution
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
    model.executionSemantics.IsExecution (testTrace includeStop) := by
  apply (model.isExecution_iff _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply (TimeInterval.mem_times_iff _ _).mpr
    refine ⟨le_rfl, ?_⟩
    have hi : i.val ≤ 2 := WithTop.coe_le_coe.mp i.property
    obtain h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    · left
      simp [testTrace, testTime, testInterval, bounded, h]
    · right
      simp [testTrace, testTime, testInterval, bounded, h]
    · left
      norm_num [testTrace, testTime, testInterval, bounded, h]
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
  · intro i
    refine ⟨?_, ?_⟩
    · intro t _
      refine ⟨rfl, ?_⟩
      have hd : HasDerivAt (fun s : ℝ ↦ s + offset i.val) 1 t :=
        HasDerivAt.add_const (offset i.val) (hasDerivAt_id' t)
      simpa [testTrace, model] using (hd.smul_const v).hasDerivWithinAt
    · intro t hstart ht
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
private theorem testTrace_final :
    model.executionSemantics.HasFinalState (testTrace True) (2, v) := by
  apply (model.hasFinalState_iff _ _).mpr
  exact ⟨testTrace_exec True, 2, rfl, 2, by
    norm_num [testTrace, testTime, testInterval, bounded, offset]⟩

example : model.executionSemantics.IsFiniteExecution (testTrace True) := by
  exact (model.isFiniteExecution_iff _).mpr
    ⟨testTrace_exec True, 2, rfl, by simp [testTrace, testTime, testInterval, bounded]⟩

-- A public-API client: the computed endpoint is reachable.
example : (2, v) ∈ model.executionSemantics.reachable :=
  (model.mem_reachable_iff _).mpr ⟨_, testTrace True, testTrace_final⟩

example : ¬ model.executionSemantics.HasFinalState (testTrace True) (2, (0 : X)) := by
  intro h
  obtain ⟨_, k, hk, t, _, ht, hs⟩ := (model.hasFinalState_iff _ _).mp h
  have hk' : k = 2 := WithTop.coe_eq_coe.mp hk
  have ht' : t = 2 := by simpa [testTrace, testTime, testInterval, bounded, hk'] using ht
  have hv : v = 0 := by
    norm_num [testTrace, offset, hk', ht'] at hs
    exact hs
  have := congrArg (fun x : X ↦ x 0) hv
  norm_num [v_apply] at this

-- Merely dropping the last endpoint preserves the execution but removes its final state.
example : model.executionSemantics.IsExecution (testTrace False) := testTrace_exec False

example : ¬ model.executionSemantics.IsFiniteExecution (testTrace False) := by
  intro h
  obtain ⟨_, k, hk, hc⟩ := (model.isFiniteExecution_iff _).mp h
  have hk' : k = 2 := WithTop.coe_eq_coe.mp hk
  simp [testTrace, testTime, testInterval, bounded, hk'] at hc

example (s : ℕ × X) : ¬ model.executionSemantics.HasFinalState (testTrace False) s := by
  intro h
  obtain ⟨_, k, hk, _, hc, _, _⟩ := (model.hasFinalState_iff _ _).mp h
  have hk' : k = 2 := WithTop.coe_eq_coe.mp hk
  simp [testTrace, testTime, testInterval, bounded, hk'] at hc

-- Turning off a guard or reset must prevent the corresponding jump.
example : ¬ ({ model with guard := fun _ ↦ ∅ } : Automaton ℕ 1).executionSemantics.IsExecution
    (testTrace True) := by
  intro h
  obtain ⟨_, _, hj, _⟩ := (Automaton.isExecution_iff _ _).mp h
  obtain ⟨_, hguard, _⟩ := hj ⟨0, zero_le⟩ (by decide)
  exact hguard

example : ¬ ({ model with reset := fun _ _ ↦ ∅ } : Automaton ℕ 1).executionSemantics.IsExecution
    (testTrace True) := by
  intro h
  obtain ⟨_, _, hj, _⟩ := (Automaton.isExecution_iff _ _).mp h
  obtain ⟨_, _, hreset⟩ := hj ⟨1, by decide⟩ (by decide)
  exact hreset

-- Even if the trajectory and all transition data are valid, it cannot start in an empty
-- initial set. In particular the state that was reachable above is no longer reachable.
example : (2, v) ∉ ({ model with init := ∅ } : Automaton ℕ 1).executionSemantics.reachable := by
  intro h
  obtain ⟨_, tr, hfinal⟩ := (Automaton.mem_reachable_iff _ _).mp h
  have hexec := ((Automaton.hasFinalState_iff _ tr _).mp hfinal).1
  exact ((Automaton.isExecution_iff _ tr).mp hexec).2.1

-- Even a valid guard and reset cannot enable a non-edge. The first edge is (0, 1), not (1, 0).
private def reversedEdge : Automaton ℕ 1 :=
  { model with
    edges := {(1, 0)}
    guard := fun _ ↦ univ
    reset := fun _ _ ↦ univ }

example : ¬ reversedEdge.executionSemantics.IsExecution (testTrace True) := by
  intro h
  obtain ⟨_, _, hj, _⟩ := (Automaton.isExecution_iff _ _).mp h
  obtain ⟨he, _, _⟩ := hj ⟨0, zero_le⟩ (by decide)
  change (0, 1) ∈ ({(1, 0)} : Set (ℕ × ℕ)) at he
  simp at he

-- Leaving the domain at an endpoint is allowed, but leaving it at the beginning
-- of this positive-duration interval is not.
example : ¬ ({ model with domain := fun _ ↦ ∅ } : Automaton ℕ 1).executionSemantics.IsExecution
    (testTrace True) := by
  intro h
  have hf := ((Automaton.isExecution_iff _ _).mp h).2.2.2
  exact (hf ⟨0, zero_le⟩).2 0 le_rfl (WithTop.coe_lt_coe.mpr zero_lt_one)

-- A mode change in the interior does not become legitimate even if it leaves
-- the continuous state, derivative, and both endpoints unchanged.
example : ¬ model.executionSemantics.IsExecution
    { testTrace True with mode := fun i t ↦ if t = 1 / 2 then 2 else i.val } := by
  intro h
  have hf := ((model.isExecution_iff _).mp h).2.2.2
  have ht : (1 / 2 : ℝ) ∈ ((testTime True).interval ⟨0, zero_le⟩).times := by
    rw [TimeInterval.mem_times_iff]
    exact ⟨by norm_num [testTime, testInterval, bounded],
      Or.inl (WithTop.coe_lt_coe.mpr (by norm_num [testTime, testInterval, bounded]))⟩
  have hm := ((hf ⟨0, zero_le⟩).1 (1 / 2) ht).1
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
    stationary.executionSemantics.IsExecution (atZero τ) := by
  apply (stationary.isExecution_iff _).mpr
  exact ⟨h, rfl, fun _ _ ↦ ⟨mem_univ _, mem_univ _, mem_univ _⟩,
    fun _ ↦ ⟨fun _ _ ↦ ⟨rfl, hasDerivWithinAt_const _ _ _⟩, fun _ _ _ ↦ mem_univ _⟩⟩

private def infiniteTime : TimeSet ⊤ where
  interval _ := bounded 0 0 le_rfl True
  joins _ _ := ⟨trivial, rfl⟩

-- A Zeno execution with infinitely many jumps at time zero has no last index.
example : stationary.executionSemantics.IsExecution (atZero infiniteTime) := by
  apply atZero_exec
  intro i
  exact (TimeInterval.mem_times_iff _ _).mpr ⟨le_rfl, Or.inr ⟨trivial, rfl⟩⟩

example (s : Unit × X) : ¬ stationary.executionSemantics.HasFinalState (atZero infiniteTime) s := by
  intro h
  obtain ⟨_, k, hk, _⟩ := (stationary.hasFinalState_iff _ _).mp h
  exact WithTop.coe_ne_top hk

private def ray : TimeSet 0 where
  interval _ := ⟨0, ⊤, False, le_top, False.elim⟩
  joins i hi := by
    have : i.val + 1 ≤ 0 := WithTop.coe_le_zero.mp hi
    omega

private theorem ray_times (i : {i : ℕ // (i : WithTop ℕ) ≤ 0}) :
    (ray.interval i).times = Ici (0 : ℝ) := by
  ext t
  simp [TimeInterval.mem_times_iff, ray]

example : stationary.executionSemantics.IsExecution (atZero ray) := by
  apply atZero_exec
  intro i
  rw [ray_times]
  exact self_mem_Ici

-- A curve of slope 1 cannot be an execution of the zero vector field.
example : ¬ stationary.executionSemantics.IsExecution
    { atZero ray with state := fun _ t ↦ t • v } := by
  intro h
  have hf := ((stationary.isExecution_iff _).mp h).2.2.2
  let i : {i : ℕ // (i : WithTop ℕ) ≤ 0} := ⟨0, le_rfl⟩
  have hmem : (0 : ℝ) ∈ (ray.interval i).times := by rw [ray_times]; exact self_mem_Ici
  have hzero : HasDerivWithinAt (fun t : ℝ ↦ t • v) 0 (ray.interval i).times 0 :=
    ((hf i).1 0 hmem).2
  rw [ray_times] at hzero
  have hv : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hv0 : v = 0 := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ hv.hasDerivWithinAt hzero
  have := congrArg (fun x : X ↦ x 0) hv0
  norm_num [v_apply] at this

private def emptyTime : TimeSet 0 where
  interval _ := bounded 0 0 le_rfl False
  joins i hi := by
    have : i.val + 1 ≤ 0 := WithTop.coe_le_zero.mp hi
    omega

-- The putative first state of an empty half-open interval is not in its time set.
example : ¬ stationary.executionSemantics.IsExecution (atZero emptyTime) := by
  intro h
  have hs := ((stationary.isExecution_iff _).mp h).1 ⟨0, le_rfl⟩
  simp [TimeInterval.mem_times_iff, atZero, emptyTime, bounded] at hs

end ControlTheory.Hybrid
