/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SharpReversalsOfOrdinaryAndPrimitiveE8ShellSizes

import Mathlib

open Finset MetaMathlibExt

example (p : ℕ → ℕ)
    (h : ∀ n : ℕ, 0 < n → n ≤ 512 →
      p n + (∑ j ∈ range n.sqrt, if (j + 2) ^ 2 ∣ n then p (n / (j + 2) ^ 2) else 0) =
        240 * ∑ j ∈ range n, if j + 1 ∣ n then (j + 1) ^ 3 else 0) : p 25 < p 24 :=
  (sharp_reversals_of_ordinary_and_primitive_e8_shell_sizes p h true).2.1
