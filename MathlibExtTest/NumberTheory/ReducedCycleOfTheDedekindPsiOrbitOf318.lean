/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedCycleOfTheDedekindPsiOrbitOf318

example :
    let T := fun n : ℕ ↦ ArithmeticFunction.dedekindPsi n - n
    T^[50] 318 = 7195230 := by
  intro T
  obtain ⟨_, h, _, _, _, _, b, _, _⟩ :=
    MetaMathlibExt.reduced_cycle_of_the_dedekind_psi_orbit_of_318
  have e := b 2 0 (by decide)
  change T^[50] 318 = 27 ^ 2 * T^[12] 318 at e
  change T^[12] 318 = 9870 at h
  rw [e, h]
  decide +kernel
