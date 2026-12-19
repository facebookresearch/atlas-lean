/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdditiveRectangleRecognition
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

open Function

example {I Ω : Type*} [Fintype I] [DecidableEq I] (f : (I → Ω) → ℝ) (o : I → Ω)
    (localEq : ∀ (x : I → Ω) (i j : I), i ≠ j → ∀ a b : Ω,
      f (update (update x i a) j b) + f x = f (update x i a) + f (update x j b)) (x : I → Ω) :
    f x = f o + ∑ i, (f (update o i (x i)) - f o) :=
  (additive_rectangle_recognition f o).1.mp localEq x
