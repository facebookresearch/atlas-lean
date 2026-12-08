/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA087571.Statement

open OpenConjectures.NumberTheory.OeisA087571




example : concatNum 10 1 = 109 := by decide
example : a 10 = 109 := by decide
example : a 1 = 0 := by decide
example : a 4 = 43 := by decide

example (h : compositeConcatenationsUnbounded) : ∃ n > 100, 1 < n ∧ ¬n.Prime ∧ a n ≠ 0 := h 100
