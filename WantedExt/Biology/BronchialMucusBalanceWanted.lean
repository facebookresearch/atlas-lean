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

/-- Net mucus volume rate of an airway,
`2π (R'_A² − R'_μ²) v' − π (R_A² − R_μ²) v − E + B`: the ciliary inflow from the two
daughter airways minus the outflow to the parent, minus the evaporation rate `E`, plus the
net rate `B` of the other mechanisms. Here `R_A` and `R_μ` are the radii of the
periciliary–mucus and mucus–lumen interfaces and `v` is the mean mucus velocity of the
airway, and `R'_A`, `R'_μ`, `v'` are those of a daughter airway; the arguments are any
reals. Karamaoun et al. (2018), Eq. (1): the left-hand side for an airway of generation
`i`, with daughters of generation `i + 1` and `0 < R_μ < R_A`. -/
noncomputable def mucusBalance
    (RA_next Rmu_next vmu_next RA Rmu vmu E B : ℝ) : ℝ :=
  2 * Real.pi * (RA_next ^ 2 - Rmu_next ^ 2) * vmu_next
    - Real.pi * (RA ^ 2 - Rmu ^ 2) * vmu - E + B

/-- Thin-layer net mucus volume rate, `4π R'_E δ' v' − 2π R_E δ v − E + B`, with `R_E` the
epithelial radius, `δ` the mucus thickness and `v` the mean mucus velocity of the airway,
`R'_E`, `δ'`, `v'` those of a daughter airway, `E` the evaporation rate and `B` the net rate
of the other mechanisms; the arguments are any reals. Karamaoun et al. (2018), Eq. (2): the
left-hand side of the source's thin-layer approximation of Eq. (1) for an airway of
generation `i`, with `δ = R_A − R_μ` and `R_μ ≃ R_A ≃ R_E`. -/
noncomputable def thinMucusBalance
    (RE_next dmu_next vmu_next RE dmu vmu E B : ℝ) : ℝ :=
  4 * Real.pi * RE_next * dmu_next * vmu_next
    - 2 * Real.pi * RE * dmu * vmu - E + B

/-- Steady mucus balance of an airway: its net mucus volume rate
`2π (R'_A² − R'_μ²) v' − π (R_A² − R_μ²) v − E + B` vanishes. Steady balance is defined by
this equation; the geometric conditions alone do not imply it. Karamaoun et al. (2018),
Eq. (1): the steady balance of an airway of generation `i`, with daughters of generation
`i + 1` and `0 < R_μ < R_A`. -/
def IsSteadyBalance
    (RA_next Rmu_next vmu_next RA Rmu vmu E B : ℝ) : Prop :=
  mucusBalance RA_next Rmu_next vmu_next RA Rmu vmu E B = 0

/-- Per-generation thin-layer correction `2δ(R_E − R_A) + δ²`, second order in the mucus
thickness `δ` and the periciliary thickness `R_E − R_A`. When `δ = R_A − R_μ` it is the gap
between the thin-layer factor `2 R_E δ` and `R_A² − R_μ²`, the annular area divided by `π`;
no declaration here states that identity. -/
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
