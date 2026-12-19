/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WrappedCounterRigidityBoundary
import Mathlib.Tactic

-- Unroll all residues in one cycle, then condition on a success within it.
-- Geometric renewal makes this the law of the final residue after any wraps.
private def reset (q : ℚ) (n : ℕ) := ((List.range n).map (fun k => (1-q)*q^k)).sum
private def readZero (q : ℚ) (n : ℕ) := (1-q)/reset q n
private def mixture (n : ℕ) := (5*readZero (2/3) n+13*readZero (4/9) n)/18

example : mixture 2=readZero (1/2) 2 ∧ mixture 3=readZero (1/2) 3 ∧ mixture 4≠readZero (1/2) 4 := by
  norm_num [mixture,readZero,reset,List.range_succ,List.sum_append]
