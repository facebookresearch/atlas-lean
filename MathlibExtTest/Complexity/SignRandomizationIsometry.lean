/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignRandomizationIsometry
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {A : Type} [Fintype A] (law : {p : A → ℝ // (∀ a, 0 < p a) ∧ ∑ a, p a = 1})
    (u : Finset (Fin 2) → (Fin 2 → A) → ℝ) (f : (Fin 2 → A) → ℝ) (dec : ∀ x, f x = ∑ S, u S x)
    (orth : ∀ S T, S ≠ T → (∑ x : Fin 2 → A, (∏ i, law.val (x i)) * u S x * u T x) = 0) :=
  (sign_randomization_isometry 2 law u f dec orth).2
