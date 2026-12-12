/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdaptiveProductCompletion
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (s : Bool → Finset (Fin 2)) (a : Bool → Fin 2 → Bool) :=
  adaptive_product_completion (fun (_ : Fin 2) (_ : Bool) => (1/2:ℝ)) (by intros; norm_num)
    (by intro; norm_num [Fintype.sum_bool]) s a
