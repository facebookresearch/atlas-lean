/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA114137EveryOddGap.Statement

open OpenConjectures.NumberTheory.OeisA114137EveryOddGap


example (h : everyOddGapOccurs) : ∃ n, OpenConjectures.NumberTheory.OeisA114137.a n = 3 := h 3 (by decide)
example : ¬Odd (2 : ℕ) := by decide
