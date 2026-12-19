/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Reversal of finite discrete-time trajectories

A second system can replay a finite trajectory backwards if each of its updates undoes the
corresponding update of the first system. Use only the input prefix that generated the forward
states, in reverse order. If the updates are mutual inverses, reaching an endpoint in a fixed
number of steps is equivalent to reaching the start from that endpoint in the reverse system.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Reverse the first `horizon` inputs of a stream. From index `horizon` onward, the stream
uses `input 0` as padding; that part is not consumed within the reversed prefix. -/
def reversePrefixInputs (input : ℕ → U) (horizon : ℕ) (n : ℕ) : U :=
  input (horizon - (n + 1))

/-- Reversing a prefix twice restores each input at an index strictly within that prefix. -/
theorem reversePrefixInputs_twice (input : ℕ → U) {horizon n : ℕ} (hn : n < horizon) :
    reversePrefixInputs (reversePrefixInputs input horizon) horizon n = input n := by
  unfold reversePrefixInputs
  congr 1
  omega

/-- Starting at the forward endpoint, the reverse system visits the forward states in
reverse order through time `horizon`. A left inverse at every update is sufficient. -/
theorem trajectory_reversePrefix (S T : Cslib.FLTS X U)
    (undo : ∀ x u, T.tr (S.tr x u) u = x) (x : X) (input : ℕ → U)
    (horizon : ℕ) {n : ℕ} (hn : n ≤ horizon) :
    trajectory T (trajectory S x input horizon) (reversePrefixInputs input horizon) n =
      trajectory S x input (horizon - n) := by
  induction n with
  | zero => simp only [trajectory_zero, Nat.sub_zero]
  | succ n ih =>
    have hn' : n ≤ horizon := Nat.le_trans (Nat.le_succ n) hn
    have hindex : horizon - n = (horizon - (n + 1)) + 1 := by omega
    rw [trajectory_succ, ih hn', hindex, trajectory_succ]
    exact undo _ _

/-- If each update has a left inverse, a forward input witness gives a reverse input witness
that reaches the initial state in the same number of steps. -/
theorem exists_reverse_trajectory (S T : Cslib.FLTS X U)
    (undo : ∀ x u, T.tr (S.tr x u) u = x) (x y : X) (horizon : ℕ)
    (h : ∃ input : ℕ → U, trajectory S x input horizon = y) :
    ∃ input : ℕ → U, trajectory T y input horizon = x := by
  obtain ⟨input, rfl⟩ := h
  refine ⟨reversePrefixInputs input horizon, ?_⟩
  simpa only [Nat.sub_self, trajectory_zero] using
    trajectory_reversePrefix S T undo x input horizon (Nat.le_refl horizon)

/-- For mutually inverse updates, fixed-horizon reachability by a total input stream is
symmetric between the forward and reverse systems. -/
theorem exists_trajectory_reverse_iff (S T : Cslib.FLTS X U)
    (undo : ∀ x u, T.tr (S.tr x u) u = x) (redo : ∀ x u, S.tr (T.tr x u) u = x)
    (x y : X) (horizon : ℕ) :
    (∃ input : ℕ → U, trajectory S x input horizon = y) ↔
      ∃ input : ℕ → U, trajectory T y input horizon = x :=
  ⟨exists_reverse_trajectory S T undo x y horizon,
    exists_reverse_trajectory T S redo y x horizon⟩

end ControlTheory
