/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-! # Route score of a synthetic route -/

namespace WantedExt.Chemistry

/-- The general total time cost, with times weighted by reciprocal hourly-cost ratios. -/
public noncomputable def totalTimeCost (tH tM CH CM : ℝ) : ℝ :=
  Real.sqrt (((CH / CM) * tH) ^ 2 + ((CM / CH) * tM) ^ 2)

/-- A step's general weighted time cost times its expenditure times its consumed mass. -/
public noncomputable def stepScore {ι : Type*} (inputs : Finset ι)
    (tH tM CH CM : ℝ) (amount price MW : ι → ℝ) : ℝ :=
  totalTimeCost tH tM CH CM *
    (tH * CH + tM * CM + ∑ i ∈ inputs, amount i * price i) *
    (∑ i ∈ inputs, amount i * MW i)

/-- The route score is the sum of the step scores divided by the positive amount of target
produced. Steps are ordered by `Fin n`; each index denotes one labware setup and cleanup, and a
one-pot multistep sequence supplies one index. The finite sets `inputs j` and `products j` identify
the materials consumed and synthesized at step `j`. An input `i` is an intermediate at step `j`
exactly when `∃ k < j, i ∈ products k`. Its purchase price is zero by `hIntermediate`, while its
consumed mass still enters `stepScore`.

All numbers use consistent units. The score has units time × money × mass / amount of substance
(for example hours × currency × grams / mole), and smaller values are preferred. Yields enter
through `amount` and `target`; unit yield is assumed only when no better estimate exists.
Reference samples have nonnegative mass and positive amount, independently of the consumed
amounts, which may be zero. Molar masses use `Chemistry.Amounts.molarMass`.

The positive hourly costs are required for the time-cost ratios. The argument `hTarget` leaves
failed routes unscored: no value is requested when the target amount is not positive.
The source's manual-only reporting convention uses `TTC = tH` separately. The general formula
used here gives `TTC = (CH / CM) * tH` when `tM = 0` under the stated sign conditions.

Source: Martin Seifrid et al., *Routescore: Punching the Ticket to More Efficient Materials
Development*, ACS Central Science 8 (2022), 122–131, Eqs. 1–3 and surrounding text.
DOI: https://doi.org/10.1021/acscentsci.1c01002. -/
public def_wanted routeScore {n : ℕ} {ι : Type*} (inputs products : Fin n → Finset ι)
    (tH tM CH CM : Fin n → ℝ) (amount price sampleMass sampleAmount : Fin n → ι → ℝ)
    (hSampleAmount : ∀ j i, 0 < sampleAmount j i)
    (hSampleMass : ∀ j, ∀ i ∈ inputs j, 0 ≤ sampleMass j i)
    (hHumanTime : ∀ j, 0 ≤ tH j)
    (hMachineTime : ∀ j, 0 ≤ tM j)
    (hHumanCost : ∀ j, 0 < CH j)
    (hMachineCost : ∀ j, 0 < CM j)
    (hAmount : ∀ j, ∀ i ∈ inputs j, 0 ≤ amount j i)
    (hPrice : ∀ j, ∀ i ∈ inputs j, 0 ≤ price j i)
    (hIntermediate : ∀ j, ∀ i ∈ inputs j, (∃ k < j, i ∈ products k) → price j i = 0)
    (target : ℝ) (hTarget : 0 < target) :
    {score : ℝ // score =
      (∑ j : Fin n, stepScore (inputs j) (tH j) (tM j) (CH j) (CM j)
        (amount j) (price j) (fun i =>
          _root_.Chemistry.Amounts.molarMass (sampleMass j i) (sampleAmount j i)
            (hSampleAmount j i).ne')) / target}

end WantedExt.Chemistry
