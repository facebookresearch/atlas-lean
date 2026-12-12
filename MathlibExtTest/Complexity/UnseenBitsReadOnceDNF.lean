/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnseenBitsReadOnceDNF
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example : ∀ h : ((j : Fin 2) → BoolCube 0) → Bool,
    (3/16:ℝ) ≤ 𝔼 x, 𝔼 y : (j : Fin 2) → BoolCube 1,
      if h x ≠ decide (∃ j, x j = (fun _ => true) ∧ y j = (fun _ => true)) then 1 else 0 := by
  have result := unseen_bits_read_once_dnf (s := 2) (fun _ => 0) (fun _ => 1)
  intro h; apply le_trans _ (result.1 h)
  apply le_trans _ result.2.2; norm_num [Fin.prod_univ_succ]
