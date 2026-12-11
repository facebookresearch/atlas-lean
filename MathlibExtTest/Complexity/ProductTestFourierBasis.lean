/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductTestFourierBasis
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {A B : Type} [Fintype A] [Finite B] [DecidableEq B] (p : A → Set.Ioc (0 : ℝ) 1)
    (b : Module.Basis B ℝ (A → ℝ)) (o : B) (unit : ∀ a, b o a = 1)
    (orth : ∀ j k, (∑ a, (p a : ℝ) * b j a * b k a) = if j = k then 1 else 0) :=
  product_test_fourier_basis p b o unit orth 2
