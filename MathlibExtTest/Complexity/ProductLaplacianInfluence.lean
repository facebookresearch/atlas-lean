/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductLaplacianInfluence
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → Set.Ioc (0 : ℝ) 1) (mass : (∑ a, (p a : ℝ)) = 1) (o : B) (φ : B → A → ℝ)
    (unit : ∀ a, φ o a = 1) (center : ∀ j, j ≠ o → (∑ a, (p a : ℝ) * φ j a) = 0)
    (F : Module.Basis (Fin 2 → B) ℝ ((Fin 2 → A) → ℝ))
    (tensor : ∀ v x, F v x = ∏ i, φ (v i) (x i))
    (fourier : ∀ g v, F.repr g v = ∑ x : Fin 2 → A, (∏ i, (p (x i) : ℝ)) * g x * F v x)
    (f : (Fin 2 → A) → ℝ) :=
  (product_laplacian_influence 2 p mass o φ unit center F tensor fourier f).2.2
