/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.WittVector.FrobeniusTeichmuller
import Mathlib.FieldTheory.Finite.Basic

/-! Tests for the Witt vector Frobenius of a Teichmüller representative: `φ([a]) = [a ^ p]` over
any commutative ring, with no characteristic hypothesis (over `ℤ` and over `ℚ`), and over `ZMod p`,
where `a ^ p = a`, it fixes `[a]`. -/

variable (p : ℕ) [Fact p.Prime]

example (a : ℤ) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p) :=
  WittVector.frobenius_teichmuller_eq p a

example (a : ℚ) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p) :=
  WittVector.frobenius_teichmuller_eq p a

example (a : ZMod p) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p a := by
  rw [WittVector.frobenius_teichmuller_eq, ZMod.pow_card]

-- The two polynomial functions behind the proof.
example : WittVector.IsPoly p fun (S : Type) (_ : CommRing S) (x : WittVector p S) =>
    WittVector.teichmuller p (x.coeff 0) :=
  WittVector.teichmuller_coeff_zero_isPoly p

example : WittVector.IsPoly p fun (S : Type) (_ : CommRing S) (x : WittVector p S) =>
    WittVector.teichmuller p (x.coeff 0 ^ p) :=
  WittVector.teichmuller_coeff_zero_pow_isPoly p
