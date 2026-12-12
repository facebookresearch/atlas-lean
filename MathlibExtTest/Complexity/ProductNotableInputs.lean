/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductNotableInputs
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (p : A → Set.Ioc (0 : ℝ) 1) (o : B)
    (b : {φ : Module.Basis B ℝ (A → ℝ) // (∀ t, φ o t = 1) ∧
      ∀ j k, (∑ t, (p t : ℝ) * φ j t * φ k t) = if j = k then 1 else 0}) (f : (Fin 3 → A) → ℝ) :=
  product_notable_inputs 3 p o b f ⟨1/2, by constructor <;> norm_num⟩
    ⟨1/4, by constructor <;> norm_num⟩
