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
  simp [Rates.output, boundaryRates, Fin.last, Matrix.cons_val_one]
  ring

-- Every reservoir and internal bond acts with its own rate, including through the middle site.
private def threeSites : Rates 3 where
  forward := ![2, 3, 5, 7]
  backward := ![11, 13, 17, 19]
  attach := ![23, 29, 31]
  detach := ![37, 41, 43]

example (a b c : ℝ) : threeSites.field ![a, b, c] =
    ![(2 + 13 * b + 23) * (1 - a) - (3 * (1 - b) + 11 + 37) * a,
      (3 * a + 17 * c + 29) * (1 - b) - (5 * (1 - c) + 13 * (1 - a) + 41) * b,
      (5 * b + 19 + 31) * (1 - c) - (7 + 17 * (1 - b) + 43) * c] := by
  funext i
  fin_cases i <;> norm_num [Rates.field, Rates.inflow, Rates.outflow, Rates.supply, Rates.loss,
    Rates.hop, threeSites, Fin.sum_univ_succ] <;> ring

-- With only forward hopping, this is the open ribosome flow model, including both endpoints.
private def forwardOnly : Rates 2 where
  forward := ![2, 3, 5]
  backward := 0
  attach := 0
  detach := 0

example (a b : ℝ) : forwardOnly.field ![a, b] =
    ![2 * (1 - a) - 3 * a * (1 - b), 3 * a * (1 - b) - 5 * b] := by
  funext i
  fin_cases i <;> norm_num [Rates.field, Rates.inflow, Rates.outflow, Rates.supply, Rates.loss,
    Rates.hop, forwardOnly, Fin.sum_univ_two] <;> ring

example : forwardOnly.PersistentRates := by
  right; left; intro i; fin_cases i <;> norm_num [forwardOnly]

example : ¬ boundaryRates.PersistentRates := by
  rintro (h | h | h)
  · have := h.2.1 0; norm_num [boundaryRates] at this
  · have := h 1; norm_num [boundaryRates] at this
  · have := h 0; norm_num [boundaryRates] at this

end MFALK
