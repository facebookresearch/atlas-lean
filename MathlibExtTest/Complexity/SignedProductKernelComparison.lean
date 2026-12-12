/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedProductKernelComparison
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : (Fin 2 → Fin 3) → ℝ) :=
  signed_product_kernel_comparison (A := Fin 3) (fun _ => 1 / 3) (by intro; norm_num)
    (by simp) 2 f
