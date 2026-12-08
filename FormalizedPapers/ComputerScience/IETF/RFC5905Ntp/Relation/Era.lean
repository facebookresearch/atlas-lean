/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.Packet
import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Spec.Era

open scoped Quic

/-!
# Relation: `ntp.go` `Time`/`Unix` vs RFC 5905 §6 eras

`Time` writes the era offset of the NTP second count, so it crosses the 2036 rollover
correctly. `Unix` reads every timestamp as era 0: it maps an era-`k` timestamp
`k · 2^32` seconds into the past (`unix_time`), which first matters at 06:28:16 UTC on
7 February 2036 (`NtpTest.Era.unix_after_rollover`; `unix_2036` is the 8 February
instance). Within era 0 the round trip loses at most one nanosecond.
-/

namespace Ntp.Relation

open Ntp Ntp.Spec Ntp.Go

theorem two_pow_32 : (2 : Int) ^ 32 = 4294967296 := by decide
theorem two_pow_63 : (2 : Int) ^ 63 = 9223372036854775808 := by decide
theorem two_pow_64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
theorem two_pow_32_nat : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide

theorem wrap64_id {x : Int} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : wrap64 x = x := by
  unfold wrap64; rw [two_pow_63, two_pow_64] at *; omega

theorem uint32Of_eq (x : Int) : (uint32Of x : Int) = eraOffset x := by
  rw [uint32Of, Int.toNat_of_nonneg (by rw [two_pow_32]; omega), eraOffset_eq_emod, two_pow_32]
  rfl

theorem frac_lt (r : Int) (h0 : 0 ≤ r) (h1 : r < 1000000000) :
    0 ≤ r * 4294967296 / 1000000000 ∧ r * 4294967296 / 1000000000 < 4294967296 := by
  constructor
  · exact Int.ediv_nonneg (by omega) (by decide)
  · rw [Int.ediv_lt_iff_lt_mul (by decide)]; omega

/-- Within `int64` range from 1900 on, `Time` computes the NTP second count `s` and the
remainder `r` exactly: its seconds are `eraOffset s`, its fraction `⌊r · 2^32 / 10^9⌋`. -/
theorem time_eq {u : Int} (h0 : 0 ≤ u + nanosecondsToUnix)
    (h1 : u + nanosecondsToUnix < 2 ^ 63) :
    ((time u).1 : Int) = eraOffset ((u + nanosecondsToUnix) / second) ∧
      ((time u).2 : Int) = (u + nanosecondsToUnix) % second * 4294967296 / second := by
  unfold time
  simp only [second, two_pow_32, two_pow_63] at *
  generalize u + nanosecondsToUnix = x at *
  have hq0 : 0 ≤ x / 1000000000 := Int.ediv_nonneg h0 (by decide)
  have hr : x - x / 1000000000 * 1000000000 = x % 1000000000 := by
    rw [Int.emod_def]; omega
  have hr0 : 0 ≤ x % 1000000000 := Int.emod_nonneg _ (by decide)
  have hr1 : x % 1000000000 < 1000000000 := Int.emod_lt_of_pos _ (by decide)
  have hm : x / 1000000000 * 1000000000 ≤ x := by omega
  have e0 : wrap64 x = x := wrap64_id (by rw [two_pow_63]; omega) (by rw [two_pow_63]; omega)
  have e1 : wrap64 (x / 1000000000 * 1000000000) = x / 1000000000 * 1000000000 :=
    wrap64_id (by rw [two_pow_63]; omega) (by rw [two_pow_63]; omega)
  have e2 : wrap64 (x % 1000000000) = x % 1000000000 :=
    wrap64_id (by rw [two_pow_63]; omega) (by rw [two_pow_63]; omega)
  have e3 : wrap64 (x % 1000000000 * 4294967296) = x % 1000000000 * 4294967296 :=
    wrap64_id (by rw [two_pow_63]; omega) (by rw [two_pow_63]; omega)
  rw [e0, Int.tdiv_eq_ediv_of_nonneg h0, e1, hr, e2, e3,
    Int.tdiv_eq_ediv_of_nonneg (by omega)]
  refine ⟨uint32Of_eq _, ?_⟩
  obtain ⟨hf0, hf1⟩ := frac_lt _ hr0 hr1
  rw [uint32Of, two_pow_32, Int.emod_eq_of_lt hf0 hf1, Int.toNat_of_nonneg hf0]

/-- `Unix(Time(t))` drops the era: for every instant from 1900 within `int64` range it
lands `era s · 2^32` seconds earlier, to within the one nanosecond the fraction loses. -/
theorem unix_time {u : Int} (h0 : 0 ≤ u + nanosecondsToUnix)
    (h1 : u + nanosecondsToUnix < 2 ^ 63) :
    let k := era ((u + nanosecondsToUnix) / second)
    u - k * eraSpan * second - 1 ≤ unix (time u).1 (time u).2 ∧
      unix (time u).1 (time u).2 ≤ u - k * eraSpan * second := by
  obtain ⟨hsec, hfrac⟩ := time_eq h0 h1
  have hrec := era_reconstruct ((u + nanosecondsToUnix) / second)
  simp only [unix, Int.shiftRight_eq_div_pow, two_pow_32_nat]
  rw [hsec, hfrac]
  have htd : nanosecondsToUnix.tdiv second = 2208988800 := by decide
  rw [htd]
  simp only [second, eraSpan] at *
  have hr0 : 0 ≤ (u + nanosecondsToUnix) % 1000000000 := Int.emod_nonneg _ (by decide)
  have hr1 : (u + nanosecondsToUnix) % 1000000000 < 1000000000 := Int.emod_lt_of_pos _ (by decide)
  have hdm : (u + nanosecondsToUnix) / 1000000000 * 1000000000 +
      (u + nanosecondsToUnix) % 1000000000 = u + nanosecondsToUnix := by
    rw [Int.emod_def]; omega
  generalize (u + nanosecondsToUnix) % 1000000000 = r at *
  generalize era ((u + nanosecondsToUnix) / 1000000000) = k at *
  generalize eraOffset ((u + nanosecondsToUnix) / 1000000000) = o at *
  generalize (u + nanosecondsToUnix) / 1000000000 = s at *
  have hf := frac_lt r hr0 hr1
  generalize hfd : r * 4294967296 / 1000000000 = f at *
  have hf1 : f * 1000000000 ≤ r * 4294967296 := by
    rw [← hfd]; exact Int.ediv_mul_le _ (by decide)
  have hf2 : r * 4294967296 < (f + 1) * 1000000000 := by
    rw [← hfd]
    exact Int.lt_ediv_add_one_mul_self (r * 4294967296) (by decide : (0 : Int) < 1000000000)
  have hn1 : f * 1000000000 / 4294967296 * 4294967296 ≤ f * 1000000000 :=
    Int.ediv_mul_le _ (by decide)
  have hn2 : f * 1000000000 < (f * 1000000000 / 4294967296 + 1) * 4294967296 := by
    exact Int.lt_ediv_add_one_mul_self (f * 1000000000) (by decide : (0 : Int) < 4294967296)
  generalize f * 1000000000 / 4294967296 = n at *
  simp only [nanosecondsToUnix] at *
  omega_nc

/-- In era 0 (from 1900 up to 2036-02-07 06:28:16 UTC, exclusive) the round trip is exact to
one nanosecond. -/
theorem unix_time_era0 {u : Int} (h0 : 0 ≤ u + nanosecondsToUnix)
    (h1 : (u + nanosecondsToUnix) / second < eraSpan) :
    u - 1 ≤ unix (time u).1 (time u).2 ∧ unix (time u).1 (time u).2 ≤ u := by
  have h2 : u + nanosecondsToUnix < 2 ^ 63 := by unfold second eraSpan at *; omega
  have := unix_time h0 h2
  have he : era ((u + nanosecondsToUnix) / second) = 0 := by
    unfold era; exact Int.ediv_eq_zero_of_lt (Int.ediv_nonneg h0 (by decide)) h1
  simp only [he, Int.zero_mul, Int.sub_zero] at this
  exact this

/-- Divergence (bug candidate, Y2036): 8 February 2036 00:00:00 UTC, era 1 offset
63,104 in RFC 5905 Figure 4, comes back from `Unix` as 1 January 1900 17:31:44 UTC. -/
theorem unix_2036 :
    time (2086041600 * 1000000000) = (63104, 0) ∧
      unix 63104 0 = (63104 - 2208988800) * 1000000000 := by
  decide

end Ntp.Relation
