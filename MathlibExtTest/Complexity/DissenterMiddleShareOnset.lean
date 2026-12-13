/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DissenterMiddleShareOnset
import Mathlib.Tactic

open Finset

-- Count the actual ordered ballots. With no repeated name, use the first ballot.
private def report (a b c : Fin 3) := if a=b then c else if a=c then b else if b=c then a else a
private def next (p : Fin 3 → ℕ) (i : Fin 3) := ∑ a, ∑ b, ∑ c,
  if report a b c=i then p a*p b*p c else 0

example : let p : Fin 3 → ℕ := ![8,2,1]; let q := next p
    q 1=430 ∧ 3*q 1<11^3 ∧ next q 1=856057330 ∧ 11^9<3*next q 1 := by decide
