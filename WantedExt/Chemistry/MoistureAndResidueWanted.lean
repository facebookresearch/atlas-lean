/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Engineering.Process.Drying

namespace WantedExt.Chemistry

/-- For initial net portion mass `m` and net mass `r` remaining after drying, in the same unit,
`apparentMoisture m r = (m - r) / m`. The measurement uses `0 < m` and `0 ≤ r ≤ m`. The function
is defined on all real inputs; its value at `m = 0` is `0` by the division convention. -/
public noncomputable def apparentMoisture (m r : ℝ) : ℝ :=
  (m - r) / m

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
public theorem_wanted moisture_and_residue (m r : ℝ)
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
        r / m = ms / (mw + ms))

end WantedExt.Chemistry
