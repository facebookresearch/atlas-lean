/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareCertificateBatchWidth
import Mathlib.Tactic

-- Propagate the four possible seen-certificate sets with integer tickets.
-- One fair check and one rare check are drawn even when the two certificates
-- first appear on different ticks. Compare guaranteed output per agent.
private def good (den n : ℕ) := Id.run do
  let mut x := 1; let mut a := 0; let mut b := 0; let mut c := 0
  for _ in List.range n do
    let nc := c*(2*den)+a*2+b*den+x
    let na := a*(2*(den-1))+x*(den-1)
    let nb := b*den+x
    x := x*(den-1); a := na; b := nb; c := nc
  return c
private def wins (den n j : ℕ) := decide (good den j*n*(2*den)^n < good den n*j*(2*den)^j)

example : (List.range 9).all (fun i => decide (i+1=4) || wins 8 4 (i+1))=true := by decide
