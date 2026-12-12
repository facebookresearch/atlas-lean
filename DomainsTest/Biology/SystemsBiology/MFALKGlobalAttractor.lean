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

-- Both reservoir conventions apply to the same coordinate for arbitrary one-site forward rates.
example (r : Rates 1) (hγ : r.backward = 0) (hβ : r.attach = 0) (hα : r.detach = 0)
    (x : Fin 1 → ℝ) : r.field x 0 = r.forward 0 * (1 - x 0) - r.forward 1 * x 0 := by
  have hend : Fin.lastCases (motive := fun _ : Fin 1 => ℝ) 0 (fun j => x j.succ) 0 = 0 :=
    Fin.lastCases_last (n := 0)
  simpa [hend] using r.field_eq_ribosomeFlow hγ hβ hα x 0

example : forwardOnly.PersistentRates := by
  right; left; intro i; fin_cases i <;> norm_num [forwardOnly]

example : ¬ boundaryRates.PersistentRates := by
  rintro (h | h | h)
  · have := h.2.1 0; norm_num [boundaryRates] at this
  · have := h 1; norm_num [boundaryRates] at this
  · have := h 0; norm_num [boundaryRates] at this

-- On a one-site chain both reservoirs act on the same coordinate. The globally attracting
-- equilibrium is the sum of the entry rates divided by the sum of all entry and exit rates.
private def oneSite : Rates 1 where
  forward := ![2, 3]
  backward := ![5, 7]
  attach := ![11]
  detach := ![13]

example {x : ℝ → Fin 1 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => oneSite.field) (Set.Ici 0))
    (ha : x 0 ∈ Set.Icc 0 1) : Filter.Tendsto x Filter.atTop (nhds ![(20 / 41 : ℝ)]) := by
  have he : oneSite.field ![20 / 41] = 0 := by
    funext i; fin_cases i
    norm_num [Rates.field, Rates.inflow, Rates.outflow, Rates.supply, Rates.loss, Rates.hop,
      oneSite, Fin.sum_univ_one]
  obtain ⟨e, _, _, hu, hlim⟩ := oneSite.globally_attracting_steadyState (by
    right; left; intro i; fin_cases i <;> norm_num [oneSite]) (fun j => Fin.elim0 j)
  have hmem : ![(20 / 41 : ℝ)] ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
    constructor <;> intro i <;> fin_cases i <;> norm_num
  rw [hu _ hmem he]
  exact hlim x hx ha

-- An undamped interior column makes the explicit exponent zero even when (P) and internal
-- connectivity hold. This is the case in which the small-overshoot estimate adds information.
private def losslessMiddle : Rates 3 where
  forward := 1
  backward := 0
  attach := 0
  detach := 0

example : losslessMiddle.eta = 0 := by
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ _).mpr
    intro i _; fin_cases i <;> norm_num [Rates.supply, Rates.loss, losslessMiddle]
  · have H := Finset.le_sup' (fun i => -(losslessMiddle.supply i + losslessMiddle.loss i))
      (Finset.mem_univ (1 : Fin 3))
    change -(losslessMiddle.supply 1 + losslessMiddle.loss 1) ≤ losslessMiddle.eta at H
    simpa [Rates.supply, Rates.loss, losslessMiddle] using H

end MFALK
