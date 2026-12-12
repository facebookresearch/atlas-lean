/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.MFALKGlobalAttractor
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete boundary checks for the two-site MFALK. -/

namespace MFALK

-- The one-sided forward entry condition need not prevent saturation of the first site.
private def boundaryRates : Rates 2 where
  forward := ![1, 0, 1]
  backward := ![0, 1, 0]
  attach := ![0, 1]
  detach := ![0, 0]

example : boundaryRates.field ![1, 1 / 2] = 0 := by
  funext i
  fin_cases i <;> norm_num [Rates.field, boundaryRates, Fin.sum_univ_two,
    MFALK.Rates.inflow, MFALK.Rates.outflow, MFALK.Rates.supply, MFALK.Rates.loss, MFALK.Rates.hop]

example (v : ℝ) : boundaryRates.output ![1, v] = 2 * v - 1 := by
  simp [Rates.output, boundaryRates, Fin.last, Matrix.cons_val_zero, Matrix.cons_val_one]
  <;> ring

end MFALK
