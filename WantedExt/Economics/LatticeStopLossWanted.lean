/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Stop-loss premiums on an arithmetic lattice
-/

open MeasureTheory

namespace WantedExt.Economics.LatticeStopLoss

/-- For an integrable real loss `S` under a probability measure, supported almost surely on
`{0, h, 2 * h, ...}` with `h > 0`, the stop-loss premium at `(j + 1) * h` equals the premium
at `j * h` minus `h * P(S > j * h)`, for every `j : ℕ`. The natural-number lattice witnesses
also imply that `S` is nonnegative almost surely; no bound on its support is assumed.
The tail event is strict because an atom at `j * h` contributes no excess loss.

Source: R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*,
Springer, author recap sheet of chapters 1–6, “Stop-loss premiums”, sheets 1–2.
Sheet 1 defines the premium as expected positive excess; sheet 2 gives the unit-lattice
recursion. The positive-spacing version stated here follows by scaling the unit lattice.
https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf -/
public theorem_wanted latticeStopLossRecurrence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℝ) (h : ℝ)
    (hS : Integrable S μ) (hh : 0 < h)
    (hs : ∀ᵐ ω ∂μ, ∃ n : ℕ, S ω = (n : ℝ) * h) (j : ℕ) :
    (∫ ω, max (S ω - ((j : ℝ) + 1) * h) 0 ∂μ) =
      (∫ ω, max (S ω - (j : ℝ) * h) 0 ∂μ) - h * μ.real {ω | (j : ℝ) * h < S ω}

end WantedExt.Economics.LatticeStopLoss
