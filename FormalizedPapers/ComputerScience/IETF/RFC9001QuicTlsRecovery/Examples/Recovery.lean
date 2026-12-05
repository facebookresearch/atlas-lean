/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Spec.Recovery

/-!
# RFC 9002 examples and boundaries
-/

namespace Quic9002Test

open Quic9002.Spec.Recovery

/-! ## §7.6.3 example (times in ms, shifted by +1 ms so the earlier RTT sample is at 0) -/

/-- PTO period 2 ms, threshold 3: duration 6 ms. Packets 2-8 (sent at 2..9 ms) are lost;
packets 1 (1 ms) and 9 (13 ms) are acknowledged. The period 2→9 ms exceeds 6 ms. -/
example : establishesPersistentCongestion 6000 (some 0) [1000, 13000] ⟨2000, true⟩ ⟨9000, true⟩ =
    true := by decide

/-- Duration not exceeded: 2→8 ms is exactly 6 ms. -/
example : establishesPersistentCongestion 6000 (some 0) [1000, 13000] ⟨2000, true⟩ ⟨8000, true⟩ =
    false := by decide

/-! ## §5.3 estimator -/

/-- 7/8 · 100 ms + 1/8 · 60 ms = 95 ms. -/
example : smoothedRttTimes8 100000 60000 = 8 * 95000 := by decide
/-- 3/4 · 10 ms + 1/4 · |100 - 60| ms = 17.5 ms. -/
example : rttvarTimes4 10000 100000 60000 = 4 * 17500 := by decide

/-! ## §6.1 thresholds -/

/-- 9/8 · 10 ms = 11.25 ms: lost at 11.25 ms, not at 11.249 ms. -/
example : lostByTime 11250 10000 8000 = true ∧ lostByTime 11249 10000 8000 = false := by decide
/-- kGranularity binds below 8/9 ms. -/
example : lostByTime 999 100 100 = false ∧ lostByTime 1000 100 100 = true := by decide
example : declaredLost 10 7 0 0 0 = true ∧ declaredLost 10 8 0 0 0 = false := by decide

/-! ## §6.2 PTO -/

example : pto 100000 10000 25000 .appData = 165000 := by decide
example : pto 100000 10000 25000 .initial = 140000 := by decide
example : pto 100000 0 25000 .handshake = 101000 := by decide
example : ptoBeforeSample 25000 .handshake = 999000 := by decide
example : ptoWithBackoff 165000 3 = 1320000 := by decide

end Quic9002Test
