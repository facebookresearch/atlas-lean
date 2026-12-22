/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdjacentTripleJitterPolarity
import Mathlib.Tactic

open InformationTheory Set

-- Knowing only a middle mass of one third leaves both choices of best lag possible.
example : let score := fun h j : ℝ => (h-j)^2/(h+j)
    let A := fun a : ℝ => let c := 2/3-a; score ((1/3)*(a^2+c/3)) ((1/3)*(a/3+c^2))
    let B := fun a : ℝ => let c := 2/3-a; score (a^2*c) (a*c^2)
    (∃ a∈Ioo (0:ℝ) (1/3),A a<B a) ∧ ∃ a∈Ioo (0:ℝ) (1/3),B a<A a := by
  intro score A B
  have h := (adjacent_triple_jitter_polarity (1/3) (by constructor <;> norm_num)).2
    (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [A,B,score,div_eq_mul_inv,mul_comm]
