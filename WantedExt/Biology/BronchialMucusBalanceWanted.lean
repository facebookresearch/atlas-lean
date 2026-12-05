/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.BronchialMucusBalanceWanted

/-- Net mucus volume rate of an airway: ciliary inflow from the two daughter
airways minus outflow to the parent, minus evaporation plus other mechanisms.
`mucusBalance RA_next Rmu_next vmu_next RA Rmu vmu E B` is
`2 * π * (RA_next ^ 2 - Rmu_next ^ 2) * vmu_next
  - π * (RA ^ 2 - Rmu ^ 2) * vmu - E + B`. -/
noncomputable def mucusBalance
    (RA_next Rmu_next vmu_next RA Rmu vmu E B : ℝ) : ℝ :=
  2 * Real.pi * (RA_next ^ 2 - Rmu_next ^ 2) * vmu_next
    - Real.pi * (RA ^ 2 - Rmu ^ 2) * vmu - E + B

/-- Thin-layer net mucus volume rate: `thinMucusBalance RE_next dmu_next vmu_next
RE dmu vmu E B` is `4 * π * RE_next * dmu_next * vmu_next
  - 2 * π * RE * dmu * vmu - E + B`. -/
noncomputable def thinMucusBalance
    (RE_next dmu_next vmu_next RE dmu vmu E B : ℝ) : ℝ :=
  4 * Real.pi * RE_next * dmu_next * vmu_next
    - 2 * Real.pi * RE * dmu * vmu - E + B

/-- Steady-balance predicate: Equation (1) of the source, the condition that the
net mucus volume rate of an airway of generation `i` vanishes. This is the
source's steady-state modelling assumption, stated here as the characterization
of steady balance rather than as a consequence of the geometric hypotheses. -/
def IsSteadyBalance
    (RA_next Rmu_next vmu_next RA Rmu vmu E B : ℝ) : Prop :=
  mucusBalance RA_next Rmu_next vmu_next RA Rmu vmu E B = 0

/-- Per-generation thin-layer correction: `thinLayerCorrection RE RA dmu` is
`2 * dmu * (RE - RA) + dmu ^ 2`, the exact gap between the thin-layer annular
factor `2 * RE * dmu` and the true annular area `RA ^ 2 - Rmu ^ 2` when
`dmu = RA - Rmu`. It is second order in the mucus thickness `dmu` and the
periciliary thickness `RE - RA`. -/
noncomputable def thinLayerCorrection (RE RA dmu : ℝ) : ℝ :=
  2 * dmu * (RE - RA) + dmu ^ 2

/-- **Mucus volume balance in a bronchial generation**: in a symmetric bronchial
tree where every airway of generation `i` divides into two airways of generation
`i + 1`, let `RA i` be the distance from the airway axis to the interface
between the periciliary layer and the mucus layer, `Rmu i` (with
`0 < Rmu i < RA i`) the distance from the axis to the interface between the
mucus and the lumen, `vmu i` the mean mucus velocity due to ciliary beating,
`E i` the volume of water evaporated per unit time (averaged over a breath),
and `B i` the net rate at which all other mechanisms add mucus volume. Let
`V t` be the mucus volume of such an airway at time `t`. Mucus conservation
(`hcons`) says the rate of change of `V` is the daughter inflow
`2 * π * (RA (i+1) ^ 2 - Rmu (i+1) ^ 2) * vmu (i+1)` minus the parent outflow
`π * (RA i ^ 2 - Rmu i ^ 2) * vmu i`, minus `E i`, plus `B i`; stationarity
(`hstat`) says `V` is constant. Together they yield the steady balance
`IsSteadyBalance` (Equation (1)), the first term being the mucus volume per unit
time brought in by ciliary transport from the two daughter airways and the
second the volume leaving towards the parent.

With mucus thickness `dmu i = RA i - Rmu i` and epithelial radius `RE i` (with
`RA i ≤ RE i`, the epithelium lying outside the periciliary-mucus interface),
when the mucus and periciliary layers are thin compared with `RE i` the source
approximates the balance by the thin-layer balance `thinMucusBalance`
(Equation (2)). The approximation is formalized quantitatively, not by exact
annular-area identifications (which would force the mid-layer radius
`RE = (RA + Rmu) / 2 < RA`, contradicting `RA ≤ RE`): the thin-layer value
equals the second-order error terms exactly, and its absolute value is bounded
by `2 * π * |vmu (i+1)|` times the correction at `i + 1` plus
`π * |vmu i|` times the correction at `i`, each correction vanishing to second
order as the layers thin.

Source: C. Karamaoun, B. Sobac, B. Mauroy, A. Van Muylem and B. Haut, "New
insights into the mechanisms controlling the bronchial mucus balance", PLOS ONE
13(6) (2018), e0199319, https://doi.org/10.1371/journal.pone.0199319; published
version (open access; PubMed Central
https://pmc.ncbi.nlm.nih.gov/articles/PMC6014679/), section "Mucus balance in
an airway", Equation (1) (balance for an airway of generation `i` with daughter
inflow, outflow, evaporation `E i` and other mechanisms `B i`) and Equation (2)
(thin-layer approximation `Rmu ≃ RA ≃ RE`). -/
public theorem_wanted mucus_volume_balance
    (i : ℕ) (RA Rmu vmu E B RE dmu : ℕ → ℝ) (V : ℝ → ℝ)
    (hmu : ∀ j, 0 < Rmu j ∧ Rmu j < RA j)
    (hδ : ∀ j, dmu j = RA j - Rmu j)
    (hRE : ∀ j, RA j ≤ RE j)
    (hcons : ∀ t, HasDerivAt V
      (mucusBalance (RA (i + 1)) (Rmu (i + 1)) (vmu (i + 1))
        (RA i) (Rmu i) (vmu i) (E i) (B i)) t)
    (hstat : ∀ t₁ t₂, V t₁ = V t₂) :
    IsSteadyBalance (RA (i + 1)) (Rmu (i + 1)) (vmu (i + 1))
        (RA i) (Rmu i) (vmu i) (E i) (B i)
      ∧ thinMucusBalance (RE (i + 1)) (dmu (i + 1)) (vmu (i + 1))
          (RE i) (dmu i) (vmu i) (E i) (B i)
        = 2 * Real.pi * vmu (i + 1)
            * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1))
          - Real.pi * vmu i
            * thinLayerCorrection (RE i) (RA i) (dmu i)
      ∧ |thinMucusBalance (RE (i + 1)) (dmu (i + 1)) (vmu (i + 1))
          (RE i) (dmu i) (vmu i) (E i) (B i)|
        ≤ 2 * Real.pi * |vmu (i + 1)|
            * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1))
          + Real.pi * |vmu i|
            * thinLayerCorrection (RE i) (RA i) (dmu i)

end WantedExt.Biology.BronchialMucusBalanceWanted
