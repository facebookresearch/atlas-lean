/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareBitPoissonCorrection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Filter
open scoped Topology

example (m : ℕ → ℕ) (p : (n : ℕ) → Fin (m n) → ℝ)
    (hp : ∀ n i, p n i ∈ Set.Icc (0 : ℝ) 1) (d : ℕ → ℝ)
    (small : ∀ n i, p n i ≤ d n) (lt : ∀ n, d n < 1) (lim : Tendsto d atTop (𝓝 0))
    (pos : ∀ n, 0 < ∑ i, p n i ^ 2) :
    Tendsto (fun n => (log (∏ i, (1-p n i)) + ∑ i, p n i) / ∑ i, p n i ^ 2)
      atTop (𝓝 (-(1/2 : ℝ))) := by
  have h := (rare_bit_poisson_correction m p hp (-1) d (by simpa using small) lt lim pos).2
  simpa [sub_eq_add_neg, div_eq_mul_inv] using h
