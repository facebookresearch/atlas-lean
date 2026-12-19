/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmoothNormsInTheMinusSixtyFiveField

open NumberField MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] (s : 𝓞 K) (b : Module.Basis (Fin 2) ℤ (𝓞 K))
    (B : ∀ i, b i = ![1, s] i) (S : s * s = -65) :
    Nat.card {z : ℤ × ℤ // z.1 ^ 2 + 65 * z.2 ^ 2 = 81} = 6 := by
  have H := (minus_sixty_five_smooth_norm_counts s b B S 0 4 0).2.1
  change Nat.card {z : ℤ × ℤ // z.1 ^ 2 + 65 * z.2 ^ 2 = 81} = _ at H
  rw [H, Nat.card_eq_fintype_card]
  decide +kernel
