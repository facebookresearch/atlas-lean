/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseParityBLRCount
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (L : (Fin 3 → ZMod 2) →+ ZMod 2) (z : Fin 3 → ZMod 2) (nz : z ≠ 0) :=
  (sparse_parity_blr_count 3 L {z}).2.1 z rfl |>.trans (ite_eq_right nz)
