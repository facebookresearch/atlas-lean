/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MertensSignExcursionsThroughTenThousand

import Mathlib

open Finset ArithmeticFunction

example : ∃ f : ℕ → ℤ,
    ((List.range' 1 10000).map f).count 0 = 406 := by
  let f (n : ℕ) := ∑ d ∈ Icc 1 n, moebius d
  have h := MetaMathlibExt.mertens_sign_excursions_through_ten_thousand.1
  exact ⟨f, congrArg (fun v : ℕ × ℕ × ℕ ↦ v.2.1) h⟩
