/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Steady bronchial mucus balance and its thin-layer error

Net mucus volume rates (`mucusBalance`, `thinMucusBalance`), the steady-balance
predicate (`IsSteadyBalance`), the per-generation thin-layer correction
(`thinLayerCorrection`), and the main theorem (`mucus_volume_balance`): for an
airway of generation `i` with `0 < R_μ < R_A`, thickness `δ = R_A − R_μ`,
epithelial radius `R_E ≥ R_A`, conserved mucus volume rate (`HasDerivAt`) and
stationary volume, the steady balance of Equation (1) holds, the thin-layer
balance of Equation (2) equals `2π v' c' − π v c` exactly, and its absolute
value is at most `2π |v'| c' + π |v| c`. The steady balance follows from
uniqueness of the derivative of a constant volume; the thin-layer identity
follows from the steady balance by unfolding the rate definitions; the bound
follows from the triangle inequality and nonnegativity of the corrections.

Source: C. Karamaoun, B. Sobac, B. Mauroy, A. Van Muylem and B. Haut, "New
insights into the mechanisms controlling the bronchial mucus balance", PLOS ONE
13(6) (2018), e0199319, https://doi.org/10.1371/journal.pone.0199319; published
version (open access; PubMed Central
https://pmc.ncbi.nlm.nih.gov/articles/PMC6014679/), section "Mucus balance in
an airway", Equation (1) (balance for an airway of generation `i` with daughter
inflow, outflow, evaporation `E(i)` and other mechanisms `B(i)`) and Equation (2)
(thin-layer approximation `R_μ ≃ R_A ≃ R_E`).
-/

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

/-- The thin-layer correction is nonnegative for a genuine mucus layer inside the
epithelium: `2δ(R_E − R_A)` is a product of nonnegative factors and `δ²` is a square. -/
private theorem correction_nonneg (RE RA Rmu : ℝ) (hlt : Rmu < RA) (hle : RA ≤ RE) :
    0 ≤ thinLayerCorrection RE RA (RA - Rmu) := by
  unfold thinLayerCorrection
  have hδ : 0 ≤ RA - Rmu := le_of_lt (sub_pos.mpr hlt)
  have hpc : 0 ≤ RE - RA := sub_nonneg.mpr hle
  have h1 : 0 ≤ 2 * (RA - Rmu) * (RE - RA) :=
    mul_nonneg (mul_nonneg zero_le_two hδ) hpc
  have h2 : 0 ≤ (RA - Rmu) ^ 2 := sq_nonneg _
  linarith

/-- A signed correction term factors through the absolute velocity:
`|a * v * c| = a * |v| * c` for nonnegative `a` and `c`. -/
private theorem abs_correction_term (a v c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |a * v * c| = a * |v| * c := by
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]

/-- **Steady mucus balance and its thin-layer error**: in a symmetric bronchial tree where every
airway of generation `i` divides into two airways of generation `i + 1`, let `R_A(i)` be the
distance from the airway axis to the interface between the periciliary layer and the mucus
layer, `R_μ(i)` (with `0 < R_μ(i) < R_A(i)`) the distance from the axis to the interface between
the mucus and the lumen, `v(i)` the mean mucus velocity due to ciliary beating, `E(i)` the volume
of water evaporated per unit time (averaged over a breath), and `B(i)` the net rate at which all
other mechanisms add mucus volume. Let `V(t)` be the mucus volume of such an airway at time `t`.
If the rate of change of `V` is the daughter inflow `2π (R_A(i+1)² − R_μ(i+1)²) v(i+1)` minus
the parent outflow `π (R_A(i)² − R_μ(i)²) v(i)`, minus `E(i)`, plus `B(i)` (mucus
conservation), and `V` is constant, then the steady balance of Equation (1) holds:
`2π (R_A(i+1)² − R_μ(i+1)²) v(i+1) − π (R_A(i)² − R_μ(i)²) v(i) − E(i) + B(i) = 0`.

Let `δ(i) = R_A(i) − R_μ(i)` be the mucus thickness and `R_E(i) ≥ R_A(i)` the epithelial radius,
and write `c(i) = 2δ(i)(R_E(i) − R_A(i)) + δ(i)²`. Then the thin-layer balance of Equation (2),
`4π R_E(i+1) δ(i+1) v(i+1) − 2π R_E(i) δ(i) v(i) − E(i) + B(i)`, equals
`2π v(i+1) c(i+1) − π v(i) c(i)` exactly, and its absolute value is at most
`2π |v(i+1)| c(i+1) + π |v(i)| c(i)`; each `c` vanishes to second order as the layers thin.
The source approximates Equation (1) by Equation (2) when the layers are thin compared with
`R_E`; exact annular-area identifications are not used, as they would force the mid-layer
radius `R_E = (R_A + R_μ)/2 < R_A`, contrary to `R_A ≤ R_E`.

Source: C. Karamaoun, B. Sobac, B. Mauroy, A. Van Muylem and B. Haut, "New
insights into the mechanisms controlling the bronchial mucus balance", PLOS ONE
13(6) (2018), e0199319, https://doi.org/10.1371/journal.pone.0199319; published
version (open access; PubMed Central
https://pmc.ncbi.nlm.nih.gov/articles/PMC6014679/), section "Mucus balance in
an airway", Equation (1) (balance for an airway of generation `i` with daughter
inflow, outflow, evaporation `E(i)` and other mechanisms `B(i)`) and Equation (2)
(thin-layer approximation `R_μ ≃ R_A ≃ R_E`). -/
public theorem mucus_volume_balance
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
            * thinLayerCorrection (RE i) (RA i) (dmu i) := by
  have hV : V = fun _ => V 0 := funext fun t => hstat t 0
  have hconst : HasDerivAt V 0 0 := by
    rw [hV]
    exact hasDerivAt_const 0 (V 0)
  have hbal : IsSteadyBalance (RA (i + 1)) (Rmu (i + 1)) (vmu (i + 1))
      (RA i) (Rmu i) (vmu i) (E i) (B i) :=
    (hcons 0).unique hconst
  have hbal_eq : mucusBalance (RA (i + 1)) (Rmu (i + 1)) (vmu (i + 1))
      (RA i) (Rmu i) (vmu i) (E i) (B i) = 0 := hbal
  have hthin : thinMucusBalance (RE (i + 1)) (dmu (i + 1)) (vmu (i + 1))
      (RE i) (dmu i) (vmu i) (E i) (B i)
      = 2 * Real.pi * vmu (i + 1)
        * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1))
        - Real.pi * vmu i * thinLayerCorrection (RE i) (RA i) (dmu i) := by
    unfold mucusBalance at hbal_eq
    unfold thinMucusBalance thinLayerCorrection
    rw [hδ (i + 1), hδ i]
    linarith [hbal_eq]
  have hc_next : 0 ≤ thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1)) := by
    rw [hδ (i + 1)]
    exact correction_nonneg _ _ _ (hmu (i + 1)).2 (hRE (i + 1))
  have hc : 0 ≤ thinLayerCorrection (RE i) (RA i) (dmu i) := by
    rw [hδ i]
    exact correction_nonneg _ _ _ (hmu i).2 (hRE i)
  have h2pi : 0 ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_nonneg
  have hbound : |thinMucusBalance (RE (i + 1)) (dmu (i + 1)) (vmu (i + 1))
      (RE i) (dmu i) (vmu i) (E i) (B i)|
      ≤ 2 * Real.pi * |vmu (i + 1)|
        * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1))
        + Real.pi * |vmu i| * thinLayerCorrection (RE i) (RA i) (dmu i) := by
    rw [hthin]
    have htri := abs_add_le
      (2 * Real.pi * vmu (i + 1)
        * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1)))
      (-(Real.pi * vmu i * thinLayerCorrection (RE i) (RA i) (dmu i)))
    have htri' : |2 * Real.pi * vmu (i + 1)
          * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1))
          - Real.pi * vmu i * thinLayerCorrection (RE i) (RA i) (dmu i)|
        ≤ |2 * Real.pi * vmu (i + 1)
          * thinLayerCorrection (RE (i + 1)) (RA (i + 1)) (dmu (i + 1))|
          + |Real.pi * vmu i * thinLayerCorrection (RE i) (RA i) (dmu i)| := by
      simpa [sub_eq_add_neg, abs_neg] using htri
    have e1 := abs_correction_term (2 * Real.pi) (vmu (i + 1)) _ h2pi hc_next
    have e2 := abs_correction_term Real.pi (vmu i) _ Real.pi_nonneg hc
    rw [e1, e2] at htri'
    exact htri'
  exact ⟨hbal, hthin, hbound⟩

end WantedExt.Biology.BronchialMucusBalanceWanted
