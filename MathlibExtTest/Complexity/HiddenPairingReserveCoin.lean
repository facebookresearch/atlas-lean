/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenPairingReserveCoin
import Mathlib.Tactic

-- Run a sale ticket by ticket: discard bidders who did not clear the
-- announced reserve, then collect the reserve or the losing bid. The two
-- books use exactly the same thirty tickets for each bidder in different pairs.
private def cash (cut price : ℕ) := ((List.range 30).map fun i =>
  let j := if i<cut then cut-1-i else 29-(i-cut)
  let a := 2*i+1; let b := 2*j+1
  if a<price then (if b<price then 0 else price) else if b<price then price else min a b).sum

example : cash 0 0=450 ∧ cash 0 20=650 ∧ cash 10 0=650 ∧ cash 10 20=600 ∧
    8400<cash 10 0+13*cash 10 20 := by decide
