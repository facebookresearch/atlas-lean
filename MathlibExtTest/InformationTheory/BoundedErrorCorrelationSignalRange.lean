/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundedErrorCorrelationSignalRange
import Mathlib.Tactic

open Set InformationTheory

-- Variances two, covariance one and error-correlation budget one half
-- permit every shared variance from zero through 4/3, and no others.
example (s : ℝ) :
    (∃ u v z : ℝ,0≤s ∧ 0<u ∧ 0≤z ∧ s+u^2=2 ∧ s+v^2+z^2=2 ∧
      s+u*v=1 ∧ (u*v)^2≤(1/2:ℝ)^2*u^2*(v^2+z^2)) ↔ s∈Icc (0:ℝ) (4/3) := by
  have e := (bounded_error_correlation_signal_range 2 2 1 (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by constructor <;> norm_num)).2.2.2.1 s
  convert e using 2; norm_num [Real.sqrt_div]
