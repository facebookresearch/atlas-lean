/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussianMonotonicity

open Matrix MeasureTheory

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- The first part, at two values `0 < s ≤ t`.
example (hY : Y.PosDef) (x : Fin g → ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    hY.periodizedGaussian t x * Real.exp (Real.pi * t * hY.intLatticeDist x ^ 2) ≤
      hY.periodizedGaussian s x * Real.exp (Real.pi * s * hY.intLatticeDist x ^ 2) :=
  (hY.periodizedGaussian_antitoneOn_and_integral_log_le.1 x) hs (hs.trans_le hst) hst

-- The second part at `t = 1`: the mean of `log f_Y(1; ·)` over `[0, 1]^g` is at most `0`.
example (hY : Y.PosDef) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian 1 x) ≤ 0 := by
  simpa using hY.periodizedGaussian_antitoneOn_and_integral_log_le.2 1 one_pos

-- A consequence of the first part: `f_Y(t; x) ≤ f_Y(s; x) exp(-π (t - s) ψ_Y(x)²)` for
-- `0 < s ≤ t`.
example (hY : Y.PosDef) (x : Fin g → ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    hY.periodizedGaussian t x ≤
      hY.periodizedGaussian s x * Real.exp (-Real.pi * (t - s) * hY.intLatticeDist x ^ 2) := by
  have h := (hY.periodizedGaussian_antitoneOn_and_integral_log_le.1 x) hs (hs.trans_le hst) hst
  have he : Real.exp (-Real.pi * (t - s) * hY.intLatticeDist x ^ 2) =
      Real.exp (Real.pi * s * hY.intLatticeDist x ^ 2) /
        Real.exp (Real.pi * t * hY.intLatticeDist x ^ 2) := by
    rw [← Real.exp_sub]
    ring_nf
  rw [he, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact h

-- For `t > 0`, `f_Y(t; ·)` is continuous on `[0, 1]^g`.
example (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (hY.periodizedGaussian t) (Set.Icc 0 1) :=
  hY.continuousOn_periodizedGaussian ht
