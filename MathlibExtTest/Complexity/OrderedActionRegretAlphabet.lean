/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrderedActionRegretAlphabet
import Mathlib.Tactic

-- Four fair action tickets per receiver type; enumerate every pair of action
-- lotteries for one message. Scores are covered by taking unions of message masks.
private def covers (a b x e : ℕ) := if x=0 then decide (3*a≤e ∧ b≤e)
  else if x=1 then decide (4-a≤e ∧ b≤e) else decide (4-a≤e ∧ 3*(4-b)≤e)
private def codes (e : ℕ) := (List.range 5).flatMap fun a => (List.range 5).map fun b =>
  (List.range 3).filter fun x => covers a b x e
private def two (e : ℕ) := (codes e).any fun l => (codes e).any fun r =>
  (List.range 3).all fun x => (l++r).contains x

example : (codes 3).contains [0,1,2]=true ∧ two 2=false ∧
    (List.range 3).all (fun x => (codes 0).any (·.contains x))=true := by decide
