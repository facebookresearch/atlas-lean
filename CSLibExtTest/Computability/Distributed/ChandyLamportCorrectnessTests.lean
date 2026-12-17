/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ChandyLamportCorrectness

/-!
# Tests for the correctness of the Chandy–Lamport snapshot algorithm

Example 2.2 and Section 4 of Chandy and Lamport, with two processes `p = false` and `q = true`,
one channel in each direction, states in `ℕ` and messages in `Unit`. Process `p` records its
state `0` and sends a marker to `q`; then `p` sends a message `M` to `q` (state `1`), `q` sends a
message `M'` to `p` (state `1`), and `q` receives the marker, records its state `1` and sends a
marker to `p`; then `p` receives `M'` (state `2`), which it records for the channel from `q`, and
receives the marker from `q`.

* The events `p sends M`, `q sends M'`, `p receives M'` form a computation with global states
  `S₀, S₁, S₂, S₃`, and the recorded global state, with `p` in state `0`, `q` in state `1`, an
  empty channel from `p` to `q` and `M'` in transit from `q` to `p`, is none of them.
* The run satisfies the hypotheses of `snapshot_correct` with `ι = 0` and `φ = 3`.
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport.CorrectnessTests

/-- One channel in each direction between `false` and `true`. -/
def net : Digraph Bool := ⟨fun i j => i ≠ j⟩

instance instDecidableRelNetAdj : DecidableRel net.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j))

/-- `p` sends `M` to `q`, moving from state `0` to state `1`. -/
def e₀ : Event Bool ℕ Unit := ⟨false, 0, 1, .send true ()⟩

/-- `q` sends `M'` to `p`, moving from state `0` to state `1`. -/
def e₁ : Event Bool ℕ Unit := ⟨true, 0, 1, .send false ()⟩

/-- `p` receives `M'` from `q`, moving from state `1` to state `2`. -/
def e₂ : Event Bool ℕ Unit := ⟨false, 1, 2, .recv true ()⟩

/-- The system of Example 2.2, with the three events of the computation. -/
def sys : System Bool ℕ Unit where
  net := net
  init := fun _ => 0
  events := {e₀, e₁, e₂}
  adj_of_send e he j m h := by
    rcases he with rfl | rfl | rfl <;> cases h <;> decide

instance instDecidableRelSysNetAdj : DecidableRel sys.net.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j))

/-- The global state after the first event. -/
def S₁ : GlobalState Bool ℕ Unit := sys.initial.next e₀

/-- The global state after the second event. -/
def S₂ : GlobalState Bool ℕ Unit := S₁.next e₁

/-- The global state after the third event. -/
def S₃ : GlobalState Bool ℕ Unit := S₂.next e₂

theorem recv_e₂ {i : Bool} {m : Unit} (h : e₂.act = .recv i m) : i = true := by
  simp only [e₂, Action.recv.injEq] at h
  exact h.1.symm

theorem isComputation : sys.IsComputation [e₀, e₁, e₂] S₃ [sys.initial, S₁, S₂, S₃] :=
  .stepL ⟨by simp [sys], ⟨rfl, (fun _ _ h => by simp [e₀] at h)⟩, rfl⟩ <|
  .stepL ⟨by simp [sys], ⟨rfl, (fun _ _ h => by simp [e₁] at h)⟩, rfl⟩ <|
  .stepL ⟨by simp [sys], ⟨rfl, (fun _ _ h => by obtain rfl := recv_e₂ h; rfl)⟩, rfl⟩ <|
  .refl S₃

/-- The states of the run of the algorithm, after each of its six steps. -/
def A₁ : SnapshotState Bool ℕ Unit := sys.snapshotInitial.recordAt net false

/-- After `p` sends `M`. -/
def A₂ : SnapshotState Bool ℕ Unit := A₁.applyEvent e₀

/-- After `q` sends `M'`. -/
def A₃ : SnapshotState Bool ℕ Unit := A₂.applyEvent e₁

/-- After `q` receives the marker from `p`, records its state and sends a marker to `p`. -/
def A₄ : SnapshotState Bool ℕ Unit := (A₃.recordAt net true).removeMarker false true

/-- After `p` receives `M'`. -/
def A₅ : SnapshotState Bool ℕ Unit := A₄.applyEvent e₂

/-- After `p` receives the marker from `q`. -/
def A₆ : SnapshotState Bool ℕ Unit := A₅.removeMarker true false

/-- The steps of the run. -/
def steps : List (SnapshotStep Bool ℕ Unit) :=
  [.record false, .event e₀, .event e₁, .marker false true, .event e₂, .marker true false]

theorem run : sys.snapshotLTS.Execution sys.snapshotInitial steps A₆
    [sys.snapshotInitial, A₁, A₂, A₃, A₄, A₅, A₆] :=
  .stepL ⟨rfl, rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by simp [e₀] at h), rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by simp [e₁] at h), rfl⟩ <|
  .stepL ⟨rfl, rfl⟩ <|
  .stepL ⟨by simp [sys], rfl, (fun _ _ h => by obtain rfl := recv_e₂ h; rfl), rfl⟩ <|
  .stepL ⟨rfl, rfl⟩ <|
  .refl A₆

theorem terminated : A₆.Terminated sys.net :=
  ⟨fun p => by cases p <;> rfl,
    fun i j h => by cases i <;> cases j <;> first | rfl | exact absurd rfl h⟩

theorem events_steps : steps.filterMap SnapshotStep.event? = [e₀, e₁, e₂] := rfl

/-- The recorded global state: `p` in state `0`, `q` in state `1`, the channel from `p` to `q`
empty and `M'` in transit from `q` to `p`. -/
theorem recordedState_eq : A₆.recordedState.state false = 0 ∧ A₆.recordedState.state true = 1 ∧
    A₆.recordedState.chan false true = [] ∧ A₆.recordedState.chan true false = [()] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The recorded global state is none of the global states of the computation. -/
example : A₆.recordedState ∉ [sys.initial, S₁, S₂, S₃] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg (fun S : GlobalState Bool ℕ Unit => S.state true) h) (by decide)
  all_goals
    exact absurd (congrArg (fun S : GlobalState Bool ℕ Unit => S.state false) h) (by decide)

/-- The run satisfies the hypotheses of `snapshot_correct`, with `ι = 0` and `φ = 3`. -/
example := snapshot_correct sys run terminated (ι := 0) (φ := 3) (by decide)
  (by rw [events_steps]; rfl)
  (fun σ₁ s σ₂ h _ => ⟨Nat.zero_le _, by
    have := ((List.prefix_append σ₁ (s :: σ₂)).filterMap SnapshotStep.event?).length_le
    rwa [← h, events_steps] at this⟩)

end Cslib.Distributed.ChandyLamport.CorrectnessTests
