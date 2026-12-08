/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA185150.Statement

open OpenConjectures.NumberTheory.OeisA185150

example : a 0 = 0 := by decide
example : a 1 = 1 := by
  norm_num [a, Nat.Ioo_eq_range', List.range', Finset.filter]
example : a 2 = 1 := by
  norm_num [a, Nat.Ioo_eq_range', List.range', Finset.filter]

example (h : quadraticResiduePrimeBetweenSquares) : 0 < a 1000000001 := h 1000000001 (by decide)
