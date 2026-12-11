/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.BronchialMucusBalance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for steady bronchial mucus balance and its thin-layer error

Two constant-geometry airways (`R_A = 3`, `R_μ = 1`, `R_E = 4`, `δ = 2`) with
nonzero ciliary velocities (`v = 5` and `v = -5`) exercise all three conclusions
of `mucus_volume_balance`: the steady balance, the exact thin-layer identity,
and the absolute-value bound, each in closed numerical form.

Source: C. Karamaoun, B. Sobac, B. Mauroy, A. Van Muylem and B. Haut, "New
insights into the mechanisms controlling the bronchial mucus balance", PLOS ONE
13(6) (2018), e0199319, https://doi.org/10.1371/journal.pone.0199319; published
version (open access; PubMed Central
https://pmc.ncbi.nlm.nih.gov/articles/PMC6014679/), section "Mucus balance in
an airway", Equation (1) (balance for an airway of generation `i` with daughter
inflow, outflow, evaporation `E(i)` and other mechanisms `B(i)`) and Equation (2)
(thin-layer approximation `R_μ ≃ R_A ≃ R_E`).
-/

namespace DomainsTest.Biology.BronchialMucusBalance

open WantedExt.Biology.BronchialMucusBalanceWanted

private def RA0 : ℕ → ℝ := fun _ => 3
private def Rmu0 : ℕ → ℝ := fun _ => 1
private def RE0 : ℕ → ℝ := fun _ => 4
private def dmu0 : ℕ → ℝ := fun _ => 2
private def vmuPos : ℕ → ℝ := fun _ => 5
private def vmuNeg : ℕ → ℝ := fun _ => -5
private noncomputable def Epos : ℕ → ℝ := fun _ => 40 * Real.pi + 7
private def Bpos : ℕ → ℝ := fun _ => 7
private def Eneg : ℕ → ℝ := fun _ => 11
private noncomputable def Bneg : ℕ → ℝ := fun _ => 40 * Real.pi + 11
private def V0 : ℝ → ℝ := fun _ => 7

/-- Positive mucus thickness shared by both test airways. -/
private theorem hmu0 : ∀ j, 0 < Rmu0 j ∧ Rmu0 j < RA0 j := by
  intro j
  unfold Rmu0 RA0
  norm_num

/-- Thickness identity shared by both test airways. -/
private theorem hd0 : ∀ j, dmu0 j = RA0 j - Rmu0 j := by
  intro j
  unfold dmu0 RA0 Rmu0
  norm_num

/-- Epithelial bound shared by both test airways. -/
private theorem hRE0 : ∀ j, RA0 j ≤ RE0 j := by
  intro j
  unfold RA0 RE0
  norm_num

/-- Stationary volume shared by both test airways. -/
private theorem hstat0 : ∀ t₁ t₂, V0 t₁ = V0 t₂ := fun _ _ => rfl

/-- The per-generation correction of the test geometry. -/
private theorem hcorr : thinLayerCorrection 4 3 2 = 8 := by
  change 2 * 2 * (4 - 3) + 2 ^ 2 = 8
  ring

/-- Vanishing net rate of the positive-velocity airway. -/
private theorem hCpos : mucusBalance (RA0 (1 + 1)) (Rmu0 (1 + 1)) (vmuPos (1 + 1))
    (RA0 1) (Rmu0 1) (vmuPos 1) (Epos 1) (Bpos 1) = 0 := by
  change 2 * Real.pi * (3 ^ 2 - 1 ^ 2) * 5 - Real.pi * (3 ^ 2 - 1 ^ 2) * 5
    - (40 * Real.pi + 7) + 7 = 0
  ring

/-- Mucus conservation of the positive-velocity airway. -/
private theorem hconsPos : ∀ t, HasDerivAt V0
    (mucusBalance (RA0 (1 + 1)) (Rmu0 (1 + 1)) (vmuPos (1 + 1))
      (RA0 1) (Rmu0 1) (vmuPos 1) (Epos 1) (Bpos 1)) t := by
  intro t
  rw [hCpos]
  unfold V0
  exact hasDerivAt_const t 7

/-- The theorem applied to the positive-velocity airway. -/
private theorem instPos : IsSteadyBalance (RA0 (1 + 1)) (Rmu0 (1 + 1)) (vmuPos (1 + 1))
      (RA0 1) (Rmu0 1) (vmuPos 1) (Epos 1) (Bpos 1)
    ∧ thinMucusBalance (RE0 (1 + 1)) (dmu0 (1 + 1)) (vmuPos (1 + 1))
        (RE0 1) (dmu0 1) (vmuPos 1) (Epos 1) (Bpos 1)
      = 2 * Real.pi * vmuPos (1 + 1)
        * thinLayerCorrection (RE0 (1 + 1)) (RA0 (1 + 1)) (dmu0 (1 + 1))
        - Real.pi * vmuPos 1 * thinLayerCorrection (RE0 1) (RA0 1) (dmu0 1)
    ∧ |thinMucusBalance (RE0 (1 + 1)) (dmu0 (1 + 1)) (vmuPos (1 + 1))
        (RE0 1) (dmu0 1) (vmuPos 1) (Epos 1) (Bpos 1)|
      ≤ 2 * Real.pi * |vmuPos (1 + 1)|
        * thinLayerCorrection (RE0 (1 + 1)) (RA0 (1 + 1)) (dmu0 (1 + 1))
        + Real.pi * |vmuPos 1| * thinLayerCorrection (RE0 1) (RA0 1) (dmu0 1) :=
  mucus_volume_balance 1 RA0 Rmu0 vmuPos Epos Bpos RE0 dmu0 V0
    hmu0 hd0 hRE0 hconsPos hstat0

/-- Steady balance of the positive-velocity airway in closed form. -/
private theorem pos_steady :
    mucusBalance 3 1 5 3 1 5 (40 * Real.pi + 7) 7 = 0 :=
  instPos.1

/-- Thin-layer identity of the positive-velocity airway in closed form. -/
private theorem pos_thin :
    thinMucusBalance 4 2 5 4 2 5 (40 * Real.pi + 7) 7 = 40 * Real.pi := by
  have hnum : thinMucusBalance 4 2 5 4 2 5 (40 * Real.pi + 7) 7
      = 2 * Real.pi * 5 * thinLayerCorrection 4 3 2
        - Real.pi * 5 * thinLayerCorrection 4 3 2 :=
    instPos.2.1
  rw [hcorr] at hnum
  have h40 : (2:ℝ) * Real.pi * 5 * 8 - Real.pi * 5 * 8 = 40 * Real.pi := by
    ring
  rw [h40] at hnum
  exact hnum

/-- Thin-layer bound of the positive-velocity airway in closed form. -/
private theorem pos_bound :
    |thinMucusBalance 4 2 5 4 2 5 (40 * Real.pi + 7) 7| ≤ 120 * Real.pi := by
  have h : |thinMucusBalance 4 2 5 4 2 5 (40 * Real.pi + 7) 7|
      ≤ 2 * Real.pi * |5| * thinLayerCorrection 4 3 2
        + Real.pi * |5| * thinLayerCorrection 4 3 2 :=
    instPos.2.2
  have h5 : |(5:ℝ)| = 5 := by norm_num
  rw [hcorr, h5] at h
  have h120 : (2:ℝ) * Real.pi * 5 * 8 + Real.pi * 5 * 8 = 120 * Real.pi := by
    ring
  rw [h120] at h
  exact h

/-- Vanishing net rate of the negative-velocity airway. -/
private theorem hCneg : mucusBalance (RA0 (3 + 1)) (Rmu0 (3 + 1)) (vmuNeg (3 + 1))
    (RA0 3) (Rmu0 3) (vmuNeg 3) (Eneg 3) (Bneg 3) = 0 := by
  change 2 * Real.pi * (3 ^ 2 - 1 ^ 2) * (-5) - Real.pi * (3 ^ 2 - 1 ^ 2) * (-5)
    - 11 + (40 * Real.pi + 11) = 0
  ring

/-- Mucus conservation of the negative-velocity airway. -/
private theorem hconsNeg : ∀ t, HasDerivAt V0
    (mucusBalance (RA0 (3 + 1)) (Rmu0 (3 + 1)) (vmuNeg (3 + 1))
      (RA0 3) (Rmu0 3) (vmuNeg 3) (Eneg 3) (Bneg 3)) t := by
  intro t
  rw [hCneg]
  unfold V0
  exact hasDerivAt_const t 7

/-- The theorem applied to the negative-velocity airway. -/
private theorem instNeg : IsSteadyBalance (RA0 (3 + 1)) (Rmu0 (3 + 1)) (vmuNeg (3 + 1))
      (RA0 3) (Rmu0 3) (vmuNeg 3) (Eneg 3) (Bneg 3)
    ∧ thinMucusBalance (RE0 (3 + 1)) (dmu0 (3 + 1)) (vmuNeg (3 + 1))
        (RE0 3) (dmu0 3) (vmuNeg 3) (Eneg 3) (Bneg 3)
      = 2 * Real.pi * vmuNeg (3 + 1)
        * thinLayerCorrection (RE0 (3 + 1)) (RA0 (3 + 1)) (dmu0 (3 + 1))
        - Real.pi * vmuNeg 3 * thinLayerCorrection (RE0 3) (RA0 3) (dmu0 3)
    ∧ |thinMucusBalance (RE0 (3 + 1)) (dmu0 (3 + 1)) (vmuNeg (3 + 1))
        (RE0 3) (dmu0 3) (vmuNeg 3) (Eneg 3) (Bneg 3)|
      ≤ 2 * Real.pi * |vmuNeg (3 + 1)|
        * thinLayerCorrection (RE0 (3 + 1)) (RA0 (3 + 1)) (dmu0 (3 + 1))
        + Real.pi * |vmuNeg 3| * thinLayerCorrection (RE0 3) (RA0 3) (dmu0 3) :=
  mucus_volume_balance 3 RA0 Rmu0 vmuNeg Eneg Bneg RE0 dmu0 V0
    hmu0 hd0 hRE0 hconsNeg hstat0

/-- Steady balance of the negative-velocity airway in closed form. -/
private theorem neg_steady :
    mucusBalance 3 1 (-5) 3 1 (-5) 11 (40 * Real.pi + 11) = 0 :=
  instNeg.1

/-- Thin-layer identity of the negative-velocity airway in closed form. -/
private theorem neg_thin :
    thinMucusBalance 4 2 (-5) 4 2 (-5) 11 (40 * Real.pi + 11)
      = -(40 * Real.pi) := by
  have hnum : thinMucusBalance 4 2 (-5) 4 2 (-5) 11 (40 * Real.pi + 11)
      = 2 * Real.pi * (-5) * thinLayerCorrection 4 3 2
        - Real.pi * (-5) * thinLayerCorrection 4 3 2 :=
    instNeg.2.1
  rw [hcorr] at hnum
  have hneg : (2:ℝ) * Real.pi * (-5) * 8 - Real.pi * (-5) * 8
      = -(40 * Real.pi) := by
    ring
  rw [hneg] at hnum
  exact hnum

/-- Thin-layer bound of the negative-velocity airway in closed form. -/
private theorem neg_bound :
    |thinMucusBalance 4 2 (-5) 4 2 (-5) 11 (40 * Real.pi + 11)|
      ≤ 120 * Real.pi := by
  have h : |thinMucusBalance 4 2 (-5) 4 2 (-5) 11 (40 * Real.pi + 11)|
      ≤ 2 * Real.pi * |-5| * thinLayerCorrection 4 3 2
        + Real.pi * |-5| * thinLayerCorrection 4 3 2 :=
    instNeg.2.2
  have h5 : |(-5:ℝ)| = 5 := by norm_num
  rw [hcorr, h5] at h
  have h120 : (2:ℝ) * Real.pi * 5 * 8 + Real.pi * 5 * 8 = 120 * Real.pi := by
    ring
  rw [h120] at h
  exact h

end DomainsTest.Biology.BronchialMucusBalance
