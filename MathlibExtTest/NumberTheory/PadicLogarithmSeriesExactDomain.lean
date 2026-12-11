/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadicLogarithmSeriesExactDomain

open MetaMathlibExt

example (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    Summable (fun n ↦ NormedSpace.logSeries ℚ_[p] ℚ_[p] n (fun _ ↦ x)) ↔ ‖x‖ < 1 := by
  simpa only [NormedSpace.logSeries_apply_eq, smul_eq_mul] using
    padic_logarithm_series_exact_domain p x
