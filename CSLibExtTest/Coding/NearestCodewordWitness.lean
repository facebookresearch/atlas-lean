/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.NearestCodewordWitness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace NearestCodewordWitnessTest
open Cslib.CodingTheory Cslib.CodingTheory.NearestCodewordWitness
private abbrev B := ZMod 2
private def ask {n : ℕ} (k : ℕ) (G : Matrix (Fin k) (Fin n) B) (v : Fin n → B) (t : ℕ) : Bool :=
  decide (∃ x : Fin k → B, hammingDist v (LinearCode.encode G x) ≤ t)
private def G : Matrix (Fin 2) (Fin 3) B := ![![1,1,0], ![0,1,1]]

-- The two rows overlap. After taking the first, the residual becomes 011, not the original 101.
example : search ask G ![1,0,1] 0 = (some ![1,1], [false,false]) := by decide +kernel

-- 111 is outside the even-parity plane. At radius one, 011 is returned and really is nearby.
example : (search ask G ![1,1,1] 0).1 = none ∧
    search ask G ![1,1,1] 1 = (some ![0,1], [true,false]) := by decide +kernel

-- The third row is the sum of the others: give precedence to the two zero prefix bits.
example : let H : Matrix (Fin 3) (Fin 3) B := ![![1,1,0], ![0,1,1], ![1,0,1]]
    search ask H ![1,0,1] 0 = (some ![0,0,1], [true,true,false]) := by decide +kernel

-- A dishonest oracle can cause rejection on a feasible target but cannot return a false witness.
example : search (fun _ _ _ _ ↦ true) G ![1,0,1] 0 = (none, [true,true]) := by decide +kernel
end NearestCodewordWitnessTest
