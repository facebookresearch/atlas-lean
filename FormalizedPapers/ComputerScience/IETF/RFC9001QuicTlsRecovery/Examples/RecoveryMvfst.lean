/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Relation.Recovery

/-!
# RFC 9002 examples against the mvfst model
-/

namespace Quic9002Test

open Quic9002.Mvfst

/-- RFC 9002 §7.6.3 example through mvfst, with PTO 2 ms (times as in `Quic9002Test.Recovery`). -/
example : isPersistentCongestion (some 2000) 2000 9000 [13000] = true := by decide

/-- One §5.3 step through mvfst (srtt 100 ms, rttvar 10 ms, sample 60 ms, no ACK delay): the
exact 95 ms and 17.5 ms. -/
example : (updateRtt ⟨some 50000, 100000, 10000, 100000, 0⟩ 60000 0).srtt = 95000 ∧
    (updateRtt ⟨some 50000, 100000, 10000, 100000, 0⟩ 60000 0).rttvar = 17500 := by
  decide

end Quic9002Test
