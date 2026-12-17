/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PeresExtractor

open InformationTheory.CoinExtraction

-- Two unequal pairs emit their second bits in input order. The equal-pair stream and
-- the last unpaired bit do not enter the von Neumann output.
example : splitPairs [false, true, true, true, true, false, false] =
    ([true, false], [true, false, true], [true]) := by decide

example : vonNeumann [true, false, false, true, true] = [false, true] := by decide

-- A one-bit extension at depth two inserts a direct output before the old recursive output.
example :
    let xs := [false, false, false, true, true]
    let ys := xs ++ [false]
    xs <+: ys ∧ peres 2 xs = [true, true] ∧ peres 2 ys = [true, false, true] ∧
      ¬ (peres 2 xs <+: peres 2 ys) := by decide
