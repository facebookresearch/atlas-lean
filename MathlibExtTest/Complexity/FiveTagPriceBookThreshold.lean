/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveTagPriceBookThreshold
import Mathlib.Tactic

-- These distinct ticket books contain only the added and removed tickets; adding
-- identical background tickets on all pairs preserves both observations.
private def left := [(0,3),(1,4),(2,5)]
private def right := [(0,5),(1,2),(3,4)]
private def marks (s : List (ℕ × ℕ)) := s.flatMap fun z => [z.1,z.2]
private def bills (s : List (ℕ × ℕ)) := s.map fun z => z.1+z.2

example : left≠right ∧ (List.range 6).all (fun i => (marks left).count i=(marks right).count i) ∧
    (List.range 11).all (fun i => (bills left).count i=(bills right).count i) ∧
    (bills left).count 5=1 := by decide
