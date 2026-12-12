/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MixedPayoffProductMeasure
import Mathlib.Tactic

/-!
# Tests for `MathlibExt.GameTheory.MixedPayoffProductMeasure`

Two players each choose between actions `0` and `1`. The row plays `0` with probability `1/4` and
the column plays `0` with probability `2/3`, independently, so the profile `(0, 0)` has mass
`1/6` under the product measure and the expected payoff of its indicator is `1/6`. A player who
never plays `0` gives that profile mass zero. Fair independent coins put mass `1/4` on `(0, 0)`,
while the diagonal fair joint law with the same marginals puts mass `1/2` there, so it is not the
product law.
-/

open MeasureTheory Convexity MathlibExt.GameTheory MathlibExt.GameTheory.MixedNashExistence

namespace MixedPayoffProductMeasureTest

/-- The probability vector on `Fin 2` playing `0` with probability `s` and `1` with `1 - s`. -/
noncomputable def coin (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple (s := s) (t := 1 - s) 0 1 hs (by linarith) (by ring)

theorem coin_weights_zero (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : (coin s hs hs1).weights 0 = s := by
  simp [coin]

theorem coin_weights_one (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (coin s hs hs1).weights 1 = 1 - s := by
  simp [coin]

/-- Row plays `0` with probability `1/4`, column with probability `2/3`. -/
noncomputable def biased : ∀ _ : Fin 2, StdSimplex ℝ (Fin 2) :=
  ![coin (1 / 4) (by norm_num) (by norm_num), coin (2 / 3) (by norm_num) (by norm_num)]

/-- The pure profile in which both players play `0`. -/
def zz : Fin 2 → Fin 2 := ![0, 0]

/-- The atom of a single action carries its weight. -/
example : (biased 0).toMeasure.real {0} = 1 / 4 := by
  simp [biased, coin_weights_zero]

example : IsProbabilityMeasure (profileMeasure biased) := inferInstance

/-- Independent biased marginals: the atom `(0, 0)` has mass `1/4 * 2/3 = 1/6`. -/
theorem biased_atom : (profileMeasure biased).real {zz} = 1 / 6 := by
  rw [profileMeasure_real_singleton, Fin.prod_univ_two]
  simp [biased, zz, coin_weights_zero]
  norm_num

/-- The same atom, read in `ℝ≥0∞` directly from `Measure.pi_singleton`. -/
example : (Measure.pi fun j => (biased j).toMeasure) {zz} =
    ENNReal.ofReal (1 / 4) * ENNReal.ofReal (2 / 3) := by
  rw [Measure.pi_singleton, Fin.prod_univ_two]
  simp [biased, zz, coin_weights_zero]

/-- The row marginal of the product law is the row's own mixed strategy. -/
example : ((profileMeasure biased).map (fun a => a 0)).real {0} = 1 / 4 := by
  rw [profileMeasure_map_eval]
  simp [biased, coin_weights_zero]

/-- Indicator payoff of the profile `(0, 0)` for player `0`. -/
noncomputable def indicatorPayoff (t : Fin 2 → Fin 2) : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
  fun _ a => if a = t then 1 else 0

theorem expectedPayoff_indicator (σ : ∀ _ : Fin 2, StdSimplex ℝ (Fin 2)) (t : Fin 2 → Fin 2) :
    expectedPayoff (A := fun _ => Fin 2) (indicatorPayoff t) σ 0 = ∏ j, (σ j).weights (t j) := by
  simp [expectedPayoff, indicatorPayoff]

/-- The product-measure integral of the indicator payoff is `1/6`. -/
theorem biased_integral :
    ∫ a, indicatorPayoff zz 0 a ∂(Measure.pi fun j => (biased j).toMeasure) = 1 / 6 := by
  rw [← expectedPayoff_eq_integral_pi, expectedPayoff_indicator, Fin.prod_univ_two]
  simp [biased, zz, coin_weights_zero]
  norm_num

/-! ### Zero probability -/

/-- The row plays `1` surely. -/
noncomputable def rowAvoidsZero : ∀ _ : Fin 2, StdSimplex ℝ (Fin 2) :=
  ![StdSimplex.single 1, coin (2 / 3) (by norm_num) (by norm_num)]

example : (rowAvoidsZero 0).toMeasure = Measure.dirac 1 := by
  simp [rowAvoidsZero]

theorem zero_atom : (profileMeasure rowAvoidsZero).real {zz} = 0 := by
  rw [profileMeasure_real_singleton, Fin.prod_univ_two]
  simp [rowAvoidsZero, zz, StdSimplex.weights_single]

theorem zero_integral :
    ∫ a, indicatorPayoff zz 0 a ∂(Measure.pi fun j => (rowAvoidsZero j).toMeasure) = 0 := by
  rw [← expectedPayoff_eq_integral_pi, expectedPayoff_indicator, Fin.prod_univ_two]
  simp [rowAvoidsZero, zz, StdSimplex.weights_single]

/-! ### Independent versus diagonal fair coins -/

/-- Both players flip independent fair coins. -/
noncomputable def fair : ∀ _ : Fin 2, StdSimplex ℝ (Fin 2) :=
  fun _ => coin (1 / 2) (by norm_num) (by norm_num)

theorem fair_atom : (profileMeasure fair).real {zz} = 1 / 4 := by
  rw [profileMeasure_real_singleton, Fin.prod_univ_two]
  simp [fair, zz, coin_weights_zero]
  norm_num

/-- One shared fair coin: both play `0` or both play `1`. -/
noncomputable def diagonal : StdSimplex ℝ (Fin 2 → Fin 2) :=
  StdSimplex.duple (s := 1 / 2) (t := 1 / 2) ![0, 0] ![1, 1] (by norm_num) (by norm_num)
    (by norm_num)

theorem diagonal_atom : diagonal.toMeasure.real {zz} = 1 / 2 := by
  have hne : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
  simp [diagonal, zz, hne]

/-- The diagonal law is not the product of fair coins. -/
theorem diagonal_ne_product : diagonal.toMeasure ≠ profileMeasure fair := by
  intro h
  have h1 := diagonal_atom
  rw [h, fair_atom] at h1
  norm_num at h1

end MixedPayoffProductMeasureTest
