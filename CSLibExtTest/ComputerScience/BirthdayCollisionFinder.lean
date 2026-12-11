/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BirthdayCollisionFinder

/-!
# Tests for the birthday collision finder

* **Five messages, four digests.** `mod4small : Fin 5 → Fin 4` is reduction modulo `4`.
  The search over the five messages queries all five and returns the collision `(0, 4)`, a
  genuine collision by `birthdayCollisionFinder`.
* **The birthday bound.** At `M = Fin 400`, `D = Fin 4` and `s = 5`, the success probability
  is at least `1 - e ^ (-5 * 4 / (2 * 4)) - 10 / 400`.
* **Even odds.** Since `400 ≥ 100 * 4` and `5 = ⌈2 * √4⌉₊ + 1`, five samples find a collision
  with probability at least `1 / 2`.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.BirthdayCollisionFinder

open Cslib.Crypto.BirthdayCollisionFinder
open Cslib.Crypto.BruteForceCollision
open Cslib.Crypto.Framework

/-! ### The test instances -/

/-- Reduction modulo `4`, from `Fin 400` to `Fin 4`. -/
def mod4' (i : Fin 400) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Reduction modulo `4`, from `Fin 5` to `Fin 4`. -/
def mod4small (i : Fin 5) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-! ### Query count and soundness -/

example (msgs : Fin 5 → Fin 400) :
    ((search (List.ofFn msgs)).queries mod4').length = 5 :=
  (birthdayCollisionFinder mod4' 5).1 msgs

example : ((search (List.ofFn fun i : Fin 5 => i)).queries mod4small).length = 5 :=
  (birthdayCollisionFinder mod4small 5).1 (fun i : Fin 5 => i)

example : (search (List.ofFn fun i : Fin 5 => i)).run mod4small = some (0, 4) := by
  decide

example : IsCollision mod4small (0, 4) :=
  (birthdayCollisionFinder mod4small 5).2.1 (fun i : Fin 5 => i) (0, 4) (by decide)

/-! ### The birthday bound -/

/-- The birthday bound at `M = Fin 400`, `D = Fin 4`, `s = 5`. -/
example : 1 - Real.exp (-(((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) / (2 * ((4 : ℕ) : ℝ))))
    - (((10 : ℕ) : ℝ)) / ((400 : ℕ) : ℝ)
    ≤ (birthdayCollisionGame mod4' 5 true).toReal := by
  have h := (birthdayCollisionFinder mod4' 5).2.2.1
  rw [show Fintype.card (Fin 4) = 4 from by simp,
    show Fintype.card (Fin 400) = 400 from by simp,
    show Nat.choose 5 2 = 10 from rfl] at h
  exact h

/-! ### Even odds -/

/-- With `400 ≥ 100 * 4` and `5 = ⌈2 * √4⌉₊ + 1`, five samples find a collision with
probability at least `1 / 2`. -/
theorem half_le_game : 1 / 2 ≤ (birthdayCollisionGame mod4' 5 true).toReal := by
  refine (birthdayCollisionFinder mod4' 5).2.2.2 ?_ ?_
  · show 100 * Fintype.card (Fin 4) ≤ Fintype.card (Fin 400)
    simp [Fintype.card_fin]
  · show (5 : ℕ) = Nat.ceil (2 * Real.sqrt ((Fintype.card (Fin 4) : ℕ) : ℝ)) + 1
    rw [show Fintype.card (Fin 4) = 4 from by simp,
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

end CSLibExtTest.ComputerScience.BirthdayCollisionFinder
