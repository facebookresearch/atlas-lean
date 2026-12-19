/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SizeBiasedCoinInterlacing
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example (p : Fin 2 → ℝ) (mono : StrictMono p) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    let G : ℝ[X] := ∏ i, (C (p i)*X+C (1-p i))
    G.derivative.eval 0 / (∑ i, p i) < 1 - p 0 := by
  obtain ⟨q, between, fac⟩ := (size_biased_coin_interlacing 1 p mono hp).2
  have nz : (∑ i, p i) ≠ 0 := (sum_pos (fun i _ => (hp i).1) univ_nonempty).ne'
  dsimp only; rw [fac, Fin.prod_univ_one, eval_mul, eval_C, eval_add, eval_mul, eval_X, eval_C,
    mul_zero, zero_add, mul_div_cancel_left₀ _ nz]
  rw [eval_C]
  exact sub_lt_sub_left (between 0).1 _
