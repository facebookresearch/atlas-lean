/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LinearMarginalAdvantage
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example (L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (rank : Module.finrank (ZMod 2) (LinearMap.range L) = 2) :
    ∃ A : Finset (Fin 3 → ZMod 2),
      ((univ.filter fun x => L x ∈ A).card : ℚ)/16 - (A.card:ℚ)/8 = 1/2 := by
  obtain ⟨A,H⟩ := (linear_marginal_advantage L).2
  refine ⟨A, ?_⟩; norm_num [rank] at H; exact H
