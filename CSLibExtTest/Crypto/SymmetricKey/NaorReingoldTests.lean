/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.NaorReingold
import Mathlib.Data.Fin.VecNotation

/-! Regression tests for the Naor–Reingold evaluation formula. -/

namespace Cslib.Crypto.NaorReingold.Tests

open Multiplicative (ofAdd)

-- In this multiplicative copy of ZMod 5, raising the generator to e gives `ofAdd e`.
private def generator : Multiplicative (ZMod 5) := ofAdd 1
private def key : Fin 3 → ZMod 5 := ![2, 3, 4]

-- For 00, 10, 01 and 11 the exponents are 2, 6 ≡ 1, 8 ≡ 3 and 24 ≡ 4 mod 5.
example : eval generator key ![false, false] = ofAdd 2 := by
  rw [eval_eq_pow]
  decide

example : eval generator key ![true, false] = ofAdd 1 := by
  rw [eval_eq_pow]
  decide

example : eval generator key ![false, true] = ofAdd 3 := by
  rw [eval_eq_pow]
  decide

example : eval generator key ![true, true] = ofAdd 4 := by
  rw [eval_eq_pow]
  decide

-- The empty string leaves just the leading exponent 3, with no selected entries.
example : eval (q := 5) (n := 0) generator ![3] Fin.elim0 = ofAdd 3 := by
  rw [eval_eq_pow]
  decide

-- A zero entry has no effect when its bit is false, and gives the identity when selected.
example : eval (q := 5) generator ![2, 3, 0] ![true, false] = ofAdd 1 := by
  rw [eval_eq_pow]
  decide

example : eval (q := 5) generator ![2, 3, 0] ![false, true] = 1 := by
  rw [eval_eq_pow]
  decide

-- The product is reduced modulo 5 even in a group where powers 6 and 1 differ.
example : eval (ofAdd (1 : ℤ)) key ![true, false] = ofAdd 1 := by
  rw [eval_eq_pow]
  decide

-- For modulus zero, the exponent is the absolute value of (-2) * 3 = -6, not -6.
example : eval (q := 0) (ofAdd (1 : ℤ)) ![-2, 3] ![true] = ofAdd 6 := by
  rw [eval_eq_pow]
  decide

-- A client can reason about arbitrary keys and lengths via the public product formula.
example {q n : ℕ} {G : Type*} [Group G] (g : G) (a : Fin (n + 1) → ZMod q) :
    eval g a (fun _ => false) = g ^ (a 0).val := by
  rw [eval_eq_pow]
  simp

end Cslib.Crypto.NaorReingold.Tests
