/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryPointFourierBasis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Matrix Real

example :
    let φ : Fin 3 → Fin 3 → ℝ := ![![1,1,1],![sqrt 2,-sqrt 2/2,-sqrt 2/2],![0,sqrt 6/2,-sqrt 6/2]]
    (∑ x,∑ y,(if x=(2:Fin 3) ∧ y=(2:Fin 3) then (1:ℝ) else 0)*(φ 2 x*φ 2 y))/9=1/6 := by
  intro φ
  have h := ((ternary_point_fourier_basis.2.2 2 2).1 2 2)
  change _=φ 2 2*φ 2 2/9 at h; rw [h]
  norm_num [φ]; nlinarith only [sq_sqrt (show 0 ≤ (6:ℝ) by norm_num)]
