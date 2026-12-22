/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ConvexSuffixRankLetterRepair
public meta import MathlibExt.Combinatorics.Words.ConvexSuffixRankLetterRepair

open LetterRepair Finset
private def fee (t : Bool) (c : Fin 4) : ℤ :=
  ∑ i : Fin 3, if c.val ≤ i.val then (if i=0 then (if t then 2 else -1) else 0) else 0
-- At the first level only cut zero is best. At the next level all three positive cuts tie.
example : (∀ c : Fin 4,(∀ d,fee false c ≤ fee false d) ↔ c=0) ∧
    (∀ c : Fin 4,(∀ d,fee true c ≤ fee true d) ↔ c≠0) := by decide
