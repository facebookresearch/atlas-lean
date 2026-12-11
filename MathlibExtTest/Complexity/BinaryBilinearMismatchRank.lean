/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryBilinearMismatchRank
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (B C : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ((Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)) :=
  (binary_bilinear_mismatch_rank B C).2.2.1
