/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedJuntaCoordinates
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A : Type} [Fintype A] {n : ℕ} (π : A → Set.Ioc (0:ℝ) 1) (m : ∑ a, (π a:ℝ) = 1)
    (I J : Finset (Fin n)) (sep : Disjoint I J) (f g : (Fin n → A) → ℝ)
    (hf : ∀ x y, (∀ i ∈ I, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ J, x i = y i) → g x = g y) :
    (∑ x, (∏ i, (π (x i):ℝ))*(f x*g x)) =
      ∑ x : Fin n → A, (∏ i, (π (x i):ℝ))*
        ((∑ y, (∏ i, (π (y i):ℝ))*f y)*(∑ y, (∏ i, (π (y i):ℝ))*g y)) := by
  simpa [Finset.disjoint_iff_inter_eq_empty.mp sep] using shared_junta_coordinates π m I J f g hf hg
