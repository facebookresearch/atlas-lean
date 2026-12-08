/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.BitwiseSubroutine

/-! Tests for black-box subroutines and the costed bitwise reduction. A subroutine that halts at
once takes time `0`; one that makes a single transition takes time `1`. At word length two, with
`choose` and `guess` halting at once and a one-transition encryptor, the reduction returns the guess
computed from the challenge at the selected coordinate and costs one transition. At word length zero
it charges no encryption. -/

@[expose] public section

namespace CSLibExtTest.Crypto.PublicKey.BitwiseSubroutine

open Cslib.Crypto.PublicKey

/-- A subroutine that halts at once and outputs `f` of its input. -/
def immediate {I O : Type} (f : I → O) : BitwiseSubroutine I O where
  State := I
  start := id
  step := fun _ => none
  output := f
  terminates := fun _ => ⟨0, rfl⟩

/-- A subroutine that makes one transition and then outputs `f` of its input. -/
def oneStep {I O : Type} (f : I → O) : BitwiseSubroutine I O where
  State := Bool × I
  start := fun x => (false, x)
  step := fun s => if s.1 then none else some (true, s.2)
  output := fun s => f s.2
  terminates := fun _ => ⟨1, rfl⟩

theorem immediate_time {I O : Type} (f : I → O) (x : I) : (immediate f).time x = 0 := by
  unfold BitwiseSubroutine.time
  exact (Nat.find_eq_zero _).2 rfl

theorem immediate_run {I O : Type} (f : I → O) (x : I) : (immediate f).run x = f x := by
  unfold BitwiseSubroutine.run
  rw [immediate_time]
  rfl

theorem oneStep_time {I O : Type} (f : I → O) (x : I) : (oneStep f).time x = 1 := by
  unfold BitwiseSubroutine.time
  rw [Nat.find_eq_iff]
  refine ⟨rfl, fun n hn => ?_⟩
  obtain rfl : n = 0 := by omega
  simp [oneStep]

/-- At length two the guess uses the challenge at coordinate `0`, and the one other coordinate
costs one encryption transition. -/
example : bitwiseReductionRun (ℓ := 2)
    (immediate fun _ : Unit × Unit => ((fun _ => false), (fun _ => true)))
    (immediate fun g : Unit × (Fin 2 → Bool) × Unit => g.2.1 0)
    (oneStep fun i : Unit × Bool × Unit => i.2.1)
    true () () 0 (fun _ => ()) true = (true, 1) := by
  simp [bitwiseReductionRun, immediate_time, immediate_run, oneStep_time, Fin.sum_univ_two]

/-- At length zero no encryption is charged. -/
example : (bitwiseReductionRun (ℓ := 0)
    (immediate fun _ : Unit × Unit => ((fun i => i.elim0), (fun i => i.elim0)))
    (immediate fun _ : Unit × (Fin 0 → Bool) × Unit => false)
    (oneStep fun i : Unit × Bool × Unit => i.2.1)
    true () () 0 (fun _ => ()) true).2 = 0 := by
  simp [bitwiseReductionRun, immediate_time]

end CSLibExtTest.Crypto.PublicKey.BitwiseSubroutine
