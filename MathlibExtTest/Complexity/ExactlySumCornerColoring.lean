/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExactlySumCornerColoring

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- The single-point grid needs only one color, including at target zero.
example : ∃ (msg : Fin 1 → Fin 1 → Fin 1) (a b : Fin 1 → Fin 1 → Fin 1 → Bool),
    ∀ x y z, (x.val + y.val + z.val = 0 ↔ a (msg x y) y z = true ∧ b (msg x y) x z = true) :=
  (exactly_sum_corner_bounds 0 1).1 ⟨fun _ _ => 0, fun x _ u _ _ _ _ => Fin.ext (by have := x.isLt; have := u.isLt; omega)⟩
