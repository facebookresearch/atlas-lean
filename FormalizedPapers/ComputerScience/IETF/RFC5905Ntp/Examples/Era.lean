/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.Era

/-!
# RFC 5905 §6 Figure 4 dates, the 2036 rollover, and `Time`/`Unix` at the boundaries
-/

namespace NtpTest.Era

open Ntp Ntp.Spec Ntp.Go Ntp.Relation

/-- Four of Figure 4's twelve dates: 1 Jan 1900 (era 0, offset 0), 1 Jan 1970 (0, 2,208,988,800), 31 Dec 1899
(era −1, offset 4,294,880,896), 8 Feb 2036 (era 1, offset 63,104). -/
theorem figure4_dates : era 0 = 0 ∧ eraOffset 0 = 0 ∧ era 2208988800 = 0 ∧
    eraOffset 2208988800 = 2208988800 ∧ era (-86400) = -1 ∧ eraOffset (-86400) = 4294880896 ∧
    era (4294967296 + 63104) = 1 ∧ eraOffset (4294967296 + 63104) = 63104 := by decide

/-- §6: ten seconds across the 2036 boundary subtract to ten, and the other way to −10. -/
theorem offset_across_2036 : offsetDiff (eraOffset (4294967296 + 5)) (eraOffset (4294967296 - 5)) = 10 ∧
    offsetDiff (eraOffset (4294967296 - 5)) (eraOffset (4294967296 + 5)) = -10 := by decide

/-- `Time` at the Unix epoch, at the last second of era 0 (7 Feb 2036 06:28:15 UTC) and
one second later, when the Seconds field wraps to 0, the value §6 reserves for unknown
time. -/
theorem time_boundaries : time 0 = (2208988800, 0) ∧
    time (2085978495 * 1000000000) = (4294967295, 0) ∧
    time (2085978496 * 1000000000) = (0, 0) := by decide

/-- Half a second is fraction 2^31; `Unix` returns it exactly. -/
theorem half_second : time 500000000 = (2208988800, 2147483648) ∧ unix 2208988800 2147483648 = 500000000 := by
  decide

/-- The round trip loses a nanosecond: 1 ns becomes fraction 4, which reads back as 0 ns. -/
theorem nanosecond_loss : time 1 = (2208988800, 4) ∧ unix 2208988800 4 = 0 := by decide

/-- Divergence witness, one second after the rollover: `Unix(Time(t))` is 2^32 seconds
early. -/
theorem unix_after_rollover : unix (time (2085978496 * 1000000000)).1 (time (2085978496 * 1000000000)).2 =
    2085978496 * 1000000000 - 4294967296 * 1000000000 := by decide

end NtpTest.Era
