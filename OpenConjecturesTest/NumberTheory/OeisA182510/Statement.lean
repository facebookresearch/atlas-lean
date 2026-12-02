/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA182510.Statement

open OpenConjectures.NumberTheory.OeisA182510



example : a 0 = 0 := by decide
example : a 3 = -1 := by decide
example : a 4 = -8 := by decide
example : a 6 = 0 := by decide

example (h : exactlyEightZeros) : ({n : ℕ | a n = 0} : Set ℕ).Finite := by
  apply Set.finite_of_ncard_ne_zero
  change Set.ncard {n : ℕ | a n = 0} = 8 at h
  rw [h]
  decide
example (h : positiveTermsEventuallyPredominate) : ∃ N, ∀ n ≥ N,
    ((Finset.range n).filter (fun k => a k < 0)).card < ((Finset.range n).filter (fun k => 0 < a k)).card := Filter.eventually_atTop.mp h
