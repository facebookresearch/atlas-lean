/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomExamplesIdentifyParity

open MathlibExt.Complexity.ParityLearning Finset
open scoped BigOperators

-- A positive failure budget can be checked using the same non-asymptotic bound.
example {m n : ℕ} (a : Fin n → ZMod 2) {δ : ℝ} (h : ((2 : ℝ)^n - 1)/2^m ≤ δ) :
    (𝔼 sample : (Fin m → Fin n → ZMod 2), if ∃ b : Fin n → ZMod 2, b ≠ a ∧
      ∀ i, dotProduct (sample i) b = dotProduct (sample i) a then (1 : ℝ) else 0) ≤ δ :=
  (random_examples_identify_parity a).trans h
