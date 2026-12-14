/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourClockPairTripleAudit
import Mathlib.Tactic

-- Enumerate all sixteen survivor masks. Under four different geometric clocks,
-- each mask receives its actual surviving and expired ticket counts at that depth.
private def masks : List ℕ → ℕ → List (ℕ × ℕ)
  | [],_ => [(0,1)]
  | p::ps,d => (masks ps d).flatMap fun (n,v) => [(n+1,p*v),(n,(d-p)*v)]
private def readout (l : List ℕ) (k j : ℕ) := ((masks (l.map (·^k)) (128^k)).map
  fun (n,v) => n.choose j*v).sum
private def a := [32,16,8,1]
private def b := [2,4,8,64]

example : readout a 1 2=readout b 1 2 ∧ readout a 2 2=readout b 2 2 ∧
    readout a 3 2=readout b 3 2 ∧ readout a 1 3≠readout b 1 3 := by decide
