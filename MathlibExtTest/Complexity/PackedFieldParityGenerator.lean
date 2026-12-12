/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PackedFieldParityGenerator
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.SmallBias Finset
open scoped BigOperators

open Module

example {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {l : ℕ}
    (basis : Basis (Fin l) (ZMod 2) K) (φ : K →ₗ[ZMod 2] ZMod 2) (nz : φ ≠ 0)
    (w : Fin 1 → Fin l → ZMod 2) (non : w ≠ 0) :=
  (packed_field_parity_generator basis φ nz w non).2
