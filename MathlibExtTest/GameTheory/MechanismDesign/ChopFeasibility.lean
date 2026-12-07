/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Examples of chopping a revenue curve under anonymous pricing

The curve `kinkCurve q = min (1/2 + q) (2 (1 - q))` has `kinkCurve 0 = 1/2`, peaks at `a = 1/2`
with value `1`, and is the line `2 (1 - q)` to `(1, 0)` after it. Chopping it at `1/2` gives
`min q (1 - q)`. The chord condition `r(a) - r(0) ≤ a (1 + r₀)` holds with equality for `r₀ = 0`.

* **Feasible instance.** At the price `2` the comparison holds. The merged equal-revenue buyer
  with mass `1/2` sells `2` with probability `1/5`.
* **Control.** At the price `1/4 < 1` the comparison fails: the left side is `1/9` and the right
  side `1/15`. The restriction to prices `p > 1` cannot be dropped. -/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- A concave curve with value `1/2` at `0`, peak `1` at `1/2`, and a line to `(1, 0)` after. -/
noncomputable def kinkCurve (q : ℝ) : ℝ := min (1 / 2 + q) (2 * (1 - q))

lemma kinkCurve_concave : ConcaveOn ℝ (Icc 0 1) kinkCurve := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

lemma kinkCurve_continuous : ContinuousOn kinkCurve (Icc 0 1) :=
  ContinuousOn.inf (by fun_prop) (by fun_prop)

lemma kinkCurve_eq_of_le {q : ℝ} (hq : q ≤ 1 / 2) : kinkCurve q = 1 / 2 + q :=
  min_eq_left (by linarith)

lemma kinkCurve_eq_of_ge {q : ℝ} (hq : 1 / 2 ≤ q) : kinkCurve q = 2 * (1 - q) :=
  min_eq_right (by linarith)

lemma kinkCurve_zero : kinkCurve 0 = 1 / 2 := by
  rw [kinkCurve_eq_of_le (q := 0) (by norm_num)]
  norm_num

lemma kinkCurve_half : kinkCurve (1 / 2) = 1 := by
  rw [kinkCurve_eq_of_le (q := 1 / 2) le_rfl]
  norm_num

lemma kinkCurve_mono : MonotoneOn kinkCurve (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [kinkCurve_eq_of_le hx.2, kinkCurve_eq_of_le hy.2]
  linarith

lemma kinkCurve_lin : ∀ q ∈ Icc (1 / 2 : ℝ) 1,
    kinkCurve q = kinkCurve (1 / 2) * (1 - q) / (1 - 1 / 2) := by
  intro q hq
  rw [kinkCurve_eq_of_ge hq.1, kinkCurve_half]
  ring

lemma chop_kinkCurve {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    chop kinkCurve (1 / 2) q = min q (1 - q) := by
  rcases le_total q (1 / 2) with h | h
  · rw [chop_eq_of_le kinkCurve_concave (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) kinkCurve_mono hq.1 h, kinkCurve_eq_of_le h, kinkCurve_zero,
      min_eq_left (show q ≤ 1 - q by linarith)]
    ring
  · rw [chop_eq_of_ge kinkCurve_concave (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) kinkCurve_mono h hq.2, kinkCurve_half, kinkCurve_zero,
      min_eq_right (show 1 - q ≤ q by linarith)]
    ring

/-! ### A feasible instance -/

example : 2 / (2 + 0) * (1 - sellQuantile kinkCurve 2) ≤
    2 / (2 + (0 + kinkCurve 0)) * (1 - sellQuantile (chop kinkCurve (1 / 2)) 2) :=
  chop_feasible kinkCurve_concave kinkCurve_continuous (by rw [kinkCurve_zero]; norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) kinkCurve_mono kinkCurve_lin
    le_rfl (by rw [kinkCurve_half, kinkCurve_zero]; norm_num) (by norm_num : (1 : ℝ) < 2)

-- The merged equal-revenue buyer with mass `1/2` sells the price `2` with probability `1/5`.
example : sellQuantile (fun q => (1 / 2 : ℝ) * (1 - q)) 2 = 1 / 5 := by
  rw [sellQuantile_equalRevenue (by norm_num) (by norm_num)]
  norm_num

/-! ### Control: a price below one -/

lemma kinkCurve_sellSet : sellSet kinkCurve (1 / 4) = Icc 0 (8 / 9) := by
  ext q
  simp only [sellSet, kinkCurve, mem_ofPred_eq, mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨h0, _⟩, _, h2⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, by linarith⟩, by linarith, by linarith⟩

lemma chop_kinkCurve_sellSet : sellSet (chop kinkCurve (1 / 2)) (1 / 4) = Icc 0 (4 / 5) := by
  ext q
  simp only [sellSet, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    rw [chop_kinkCurve ⟨h0, h1⟩] at h
    exact ⟨h0, by linarith [min_le_right q (1 - q)]⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0, by linarith⟩, ?_⟩
    rw [chop_kinkCurve ⟨h0, by linarith⟩]
    exact le_min (by linarith) (by linarith)

-- At the price `1/4` the comparison fails: `1/9` on the left, `1/15` on the right.
example : ¬ (1 / 4 / (1 / 4 + 0) * (1 - sellQuantile kinkCurve (1 / 4)) ≤
    1 / 4 / (1 / 4 + (0 + kinkCurve 0)) * (1 - sellQuantile (chop kinkCurve (1 / 2)) (1 / 4))) := by
  have h1 : sellQuantile kinkCurve (1 / 4) = 8 / 9 := by
    rw [sellQuantile, kinkCurve_sellSet, csSup_Icc (show (0 : ℝ) ≤ 8 / 9 by norm_num)]
  have h2 : sellQuantile (chop kinkCurve (1 / 2)) (1 / 4) = 4 / 5 := by
    rw [sellQuantile, chop_kinkCurve_sellSet, csSup_Icc (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
  rw [h1, h2, kinkCurve_zero]
  norm_num

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.chop_feasible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chop_feasible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.sellQuantile_equalRevenue' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sellQuantile_equalRevenue
