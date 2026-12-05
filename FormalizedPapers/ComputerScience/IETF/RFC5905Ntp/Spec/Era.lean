/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Basic

open scoped Quic

/-!
# RFC 5905 §6: timestamps, eras and the 2036 rollover

A 64-bit timestamp carries 32 bits of seconds and 32 bits of fraction. Seconds count
from the prime epoch, 0 h 1 January 1900 UTC; the field wraps every 2^32 seconds, so a
full count `s` is an era number and an era offset. §6 permits only two's-complement
subtraction on timestamps and states that it is correct across an era boundary when the
two clocks are within 68 years (2^31 seconds) of each other.
-/

namespace Ntp.Spec

/-- Seconds per era: 2^32. -/
def eraSpan : Int := 4294967296

/-- §6: "era = s / 2^(32)", floor division, which "works for positive and negative dates". -/
def era (s : Int) : Int := s / eraSpan

/-- §6: "timestamp = s - era * 2^(32)", the Era Offset (the timestamp's Seconds field). -/
def eraOffset (s : Int) : Int := s - era s * eraSpan

/-- Figure 4: 1 January 1970, the Unix epoch, is era 0 offset 2,208,988,800. -/
def unixEpochSeconds : Int := 2208988800

/-- The 32-bit two's-complement reading of a residue in `[0, 2^32)`. -/
def signed32 (x : Int) : Int := if x < 2147483648 then x else x - eraSpan

/-- §6 timestamp subtraction, Seconds fields only: the 32-bit two's-complement difference of
two offsets. Fractions are not modeled; the result lies in `[-2^31, 2^31)`, the machine
reading of "within 68 years". -/
def offsetDiff (a b : Int) : Int := signed32 ((a - b) % eraSpan)

theorem eraOffset_eq_emod (s : Int) : eraOffset s = s % eraSpan := by
  unfold eraOffset era; rw [Int.emod_def, Int.mul_comm]

/-- The offset is a valid 32-bit Seconds field. -/
theorem eraOffset_range (s : Int) : 0 ≤ eraOffset s ∧ eraOffset s < eraSpan := by
  rw [eraOffset_eq_emod]; unfold eraSpan; omega_nc

/-- §6: "s = era * 2^(32) + timestamp". -/
theorem era_reconstruct (s : Int) : era s * eraSpan + eraOffset s = s := by
  unfold eraOffset; omega

/-- §6: two timestamps within 68 years of each other give their true difference, even
when they fall in adjacent eras. -/
theorem offsetDiff_eq (s₁ s₂ : Int) (h₁ : -2147483648 ≤ s₁ - s₂)
    (h₂ : s₁ - s₂ < 2147483648) : offsetDiff (eraOffset s₁) (eraOffset s₂) = s₁ - s₂ := by
  simp only [offsetDiff, signed32, eraOffset_eq_emod, eraSpan]
  split <;> omega

end Ntp.Spec
