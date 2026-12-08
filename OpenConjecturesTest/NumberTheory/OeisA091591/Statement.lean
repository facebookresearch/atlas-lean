/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA091591.Statement

open OpenConjectures.NumberTheory.OeisA091591



example : a 3 = 1 := by decide
example : a 9 = 0 := by decide
example : a 0 = 0 := by decide

example (h : twinPrimesBetweenSquares) : 0 < a 123 := h 123 (by decide)
example : ¬(122 : ℕ) > 122 := by decide
