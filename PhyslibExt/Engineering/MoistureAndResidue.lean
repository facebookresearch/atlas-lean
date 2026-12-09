/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Engineering.Process.Drying

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Apparent moisture and residue of a weighed food portion

## i. Overview

For an initial net food portion mass `m > 0` and an analytically dried net
residue `0 ≤ r ≤ m`, apparent wet-basis moisture is `(m - r) / m` and the
complementary residue fraction is `r / m`; multiplying either by `100` gives
its percentage. Net masses subtract the empty-container tare from the gross
weighings, in the same unit. Zero residue and zero mass loss are permitted.
The apparent fraction equals `Engineering.Process.Drying.wetBasis (m - r) r`,
lies in `[0, 1]`, is invariant under a common tare shift, and satisfies the
additive mass-balance error formula with retained, entered, escaped, regained,
formed, consumed, matrix-change and tare-drift terms. Under the ideal drying
conditions the mass loss is the original water mass, the residue is the
original dry-solids mass, and the apparent fraction identifies the original
wet-basis water content. Numerical values after a consistent choice of mass
units; dimensions are not tracked.

## ii. Key results

- `WantedExt.Chemistry.apparentMoisture`: apparent wet-basis moisture
  `(m - r) / m` of a weighed portion.
- `WantedExt.Chemistry.moisture_and_residue`: definition, wet-basis form,
  bounds, complementarity, percentages, tare invariance, the additive
  mass-balance error formula, and the ideal-drying identification.

## iii. Table of contents

- A. Apparent moisture and residue

## iv. References

- D. J. McClements, Determination of Moisture and Total Solids, §§3.4.1 and 3.4.3,
  https://people.umass.edu/~mcclemen/581Moisture.html (drying measurements and qualitative error
  mechanisms only). The additive balance is a modeling assumption of this statement, not a formula
  from McClements.
-/

public section

namespace WantedExt.Chemistry

/-! ## A. Apparent moisture and residue -/

/-- For initial net portion mass `m` and net mass `r` remaining after drying, in the same unit,
`apparentMoisture m r = (m - r) / m`. The measurement uses `0 < m` and `0 ≤ r ≤ m`. The function
is defined on all real inputs; its value at `m = 0` is `0` by the division convention. -/
public noncomputable def apparentMoisture (m r : ℝ) : ℝ :=
  (m - r) / m

set_option linter.unusedVariables false in
/-- **Apparent moisture and residue of a weighed food portion.** For an initial net food
portion mass `m > 0` and an analytically dried net residue `0 ≤ r ≤ m`, apparent wet-basis
moisture is `(m - r) / m`, and the complementary residue fraction is `r / m`. Multiplying
either fraction by `100` gives its percentage. Net masses subtract the empty-container tare
from the gross weighings, in the same unit. Zero residue and zero mass loss are permitted.

The refinement uses an explicit additive mass balance. `mw` and `ms` are the original
water and non-water masses; `retained`, `entered`, `escaped`, and `regained` are water
remaining after drying, incoming material, outgoing non-water material, and water regained
before weighing. `formed` and `consumed` are water formed or consumed by reaction, with
opposite changes to the non-water matrix; `matrixChange` is any other signed change to
that matrix. Both weighings subtract the original tare, so `tareChange` is its signed drift.
These balance equations are modeling hypotheses, not conclusions supplied by the balance.

When all initial water is removed, no material enters, no non-water material leaves,
the matrix is unchanged, no water is formed or consumed, the tare is unchanged, and
no water is regained, the mass loss is the original water mass and the residue is the
original dry-solids mass. Under these conditions the apparent fraction identifies
the original wet-basis water content. The error formula also records that retained water
counts as residue, while escaped non-water material and reaction-formed water that is lost
count as apparent moisture; complementarity holds regardless of these errors.
The statement concerns only the weighed portion.

Source: D. J. McClements, Determination of Moisture and Total Solids, §§3.4.1 and 3.4.3,
https://people.umass.edu/~mcclemen/581Moisture.html (drying measurements and qualitative error
mechanisms only). The additive balance is a modeling assumption of this statement, not a formula
from McClements. -/
public theorem moisture_and_residue (m r : ℝ)
    (hm : 0 < m) (hr : 0 ≤ r) (hrm : r ≤ m) :
    let wApp := apparentMoisture m r
    wApp = (m - r) / m ∧
    wApp = Engineering.Process.Drying.wetBasis (m - r) r ∧
    0 ≤ wApp ∧ wApp ≤ 1 ∧
    r / m = 1 - wApp ∧
    wApp + r / m = 1 ∧
    100 * (r / m) = 100 - 100 * wApp ∧
    (∀ tare : ℝ,
      apparentMoisture ((m + tare) - tare) ((r + tare) - tare) = wApp) ∧
    ∀ (mw ms retained entered escaped matrixChange formed consumed regained tareChange : ℝ),
      ∀ (hmw : 0 ≤ mw) (hms : 0 ≤ ms)
        (hRetained : 0 ≤ retained) (hEntered : 0 ≤ entered) (hEscaped : 0 ≤ escaped)
        (hFormed : 0 ≤ formed) (hConsumed : 0 ≤ consumed) (hRegained : 0 ≤ regained)
        (hInitial : m = mw + ms)
        (hFinal : r = ms + retained + entered - escaped + matrixChange - formed + consumed +
          regained + tareChange),
      wApp = (mw - retained - entered + escaped - matrixChange + formed - consumed -
        regained - tareChange) / m ∧
      (∀ (hAllWaterRemoved : retained = 0) (hNoEntry : entered = 0)
        (hNoNonWaterLoss : escaped = 0) (hMatrixUnchanged : matrixChange = 0)
        (hNoFormation : formed = 0) (hNoConsumption : consumed = 0)
        (hTareUnchanged : tareChange = 0) (hNoRegain : regained = 0),
        m - r = mw ∧ r = ms ∧
        wApp = Engineering.Process.Drying.wetBasis mw ms ∧
        r / m = ms / (mw + ms)) := by
  have hm' : m ≠ 0 := ne_of_gt hm
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold apparentMoisture Engineering.Process.Drying.wetBasis
    congr 1
    ring
  · unfold apparentMoisture
    exact div_nonneg (by linarith) (le_of_lt hm)
  · unfold apparentMoisture
    rw [div_le_one hm]
    linarith
  · unfold apparentMoisture
    field_simp
    ring
  · unfold apparentMoisture
    field_simp
    ring
  · unfold apparentMoisture
    field_simp
    ring
  · intro tare
    unfold apparentMoisture
    rw [add_sub_cancel_right, add_sub_cancel_right]
  · intro mw ms retained entered escaped matrixChange formed consumed regained
      tareChange hmw hms hRetained hEntered hEscaped hFormed hConsumed hRegained
      hInitial hFinal
    constructor
    · unfold apparentMoisture
      have hmr : m - r = mw - retained - entered + escaped - matrixChange +
          formed - consumed - regained - tareChange := by
        linarith
      rw [hmr]
    · intro hAllWaterRemoved hNoEntry hNoNonWaterLoss hMatrixUnchanged
        hNoFormation hNoConsumption hTareUnchanged hNoRegain
      have hrms : r = ms := by
        rw [hFinal, hAllWaterRemoved, hNoEntry, hNoNonWaterLoss,
          hMatrixUnchanged, hNoFormation, hNoConsumption, hNoRegain,
          hTareUnchanged]
        ring
      have hmrmw : m - r = mw := by
        rw [hInitial, hrms]
        ring
      refine ⟨hmrmw, hrms, ?_, ?_⟩
      · unfold apparentMoisture Engineering.Process.Drying.wetBasis
        rw [hmrmw, hInitial]
      · rw [hrms, hInitial]

end WantedExt.Chemistry
