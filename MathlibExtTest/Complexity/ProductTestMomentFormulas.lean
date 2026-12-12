/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductTestMomentFormulas
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (p : A → Set.Ioc (0 : ℝ) 1) (o : B)
    (F : Module.Basis (Fin 2 → B) ℝ ((Fin 2 → A) → ℝ)) (one : ∀ x, F (fun _ => o) x = 1)
    (orth : ∀ u v, (∑ x : Fin 2 → A, (∏ i, (p (x i) : ℝ)) * F u x * F v x) =
      if u = v then 1 else 0) (f g : (Fin 2 → A) → ℝ) :=
  (product_test_moment_formulas 2 p o F one orth f g).2.2.2.2
