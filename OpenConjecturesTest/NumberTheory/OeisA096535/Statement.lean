/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA096535.Statement

open OpenConjectures.NumberTheory.OeisA096535



example : a 0 = 1 := by decide
example : a 2 = 0 := by decide
example : a 7 = 5 := by decide

example (h : allValuesRecur) : ∃ i > 100, a i = 0 := h 0 100
