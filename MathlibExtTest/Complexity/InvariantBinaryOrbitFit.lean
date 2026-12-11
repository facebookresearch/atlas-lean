/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InvariantBinaryOrbitFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {G X : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X] [MulAction G X]
    (f : X → Bool) (fixed : ∀ (g : G) x, f (g • x) = f x) :
    (𝔼 x, 𝔼 g : G, if f (g • x) = f x then (0:ℝ) else 1) = 0 := by
  have h := (invariant_binary_orbit_fit (G := G) f).2.2.1 f fixed
  simp only [ite_true,Fintype.expect_const] at h
  have b := (invariant_binary_orbit_fit (G := G) f).2.2.2.2.2
  refine le_antisymm (b.trans ?_) (by simp [fixed])
  linarith only [h]
