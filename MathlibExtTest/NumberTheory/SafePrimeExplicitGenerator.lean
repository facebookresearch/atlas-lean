/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SafePrimeExplicitGenerator

-- At 23 the positive sign has order 11, so the negative sign must generate.
example : IsPrimitiveRoot (-2 : ZMod 23) 22 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have H := ZMod.two_or_neg_two_primitive_safe_prime (p := 23) (q := 11) (by decide) (by decide)
  apply H.resolve_left
  intro h
  exact (by decide : ¬22 ∣ 11) (h.dvd_of_pow_eq_one 11 (by decide +kernel))
