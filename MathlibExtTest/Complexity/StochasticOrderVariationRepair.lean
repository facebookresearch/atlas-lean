/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StochasticOrderVariationRepair
import Mathlib.Tactic

open MathlibExt.Probability Finset

example (n : ℕ) (F G : ℕ → ℝ) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (f1 : F (n + 1) = 1) (g1 : G (n + 1) = 1) (fm : Monotone F) (gm : Monotone G)
    (k : ℕ) (hk : k ≤ n) (gap : G k < F k) :
    ¬∃ u : ℕ → ℝ, (u 0=0 ∧ u (n+1)=1 ∧ Monotone u ∧ ∀ j≤n+1,u j≤G j) ∧
      (∑ j∈range (n+1), |(F (j+1)-F j)-(u (j+1)-u j)|)/2=0 := by
  obtain ⟨_,_,least,_⟩ := stochastic_order_variation_repair n F G f0 g0 f1 g1 fm gm
  intro free; have h := least.2 (show (0:ℝ)∈_ from free)
  have z := le_sup' (fun j => F j-G j) (mem_range.mpr (Nat.lt_succ_of_le hk))
  linarith only [h,z,gap]
