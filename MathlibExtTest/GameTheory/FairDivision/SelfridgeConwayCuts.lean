/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayCuts
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for cuts inside an interval and equal trisections

Two concrete valuations, shared with the other Selfridge–Conway tests: `unif`, the length of the
part of a set inside `[0, 1]`, and `rightHalf`, twice the length of the part inside `[1/2, 1]`.
Their evaluation queries have closed forms (`unif_eval`, `rightHalf_eval`), from which the cut
responses follow by the leastness of a Robertson–Webb cut (`cutFrom_eq_of`).

* `unif` trisects any interval into equal lengths (`unif_trisect`); `rightHalf` trisects the cake
  at `2/3` and `5/6` (`rightHalf_trisect_cake`), so its first piece `[0, 2/3]` is the longest.
* On the plateau `[0, 1/2]` of `rightHalf`, every point is a valid answer to `cut(0, 0)`; the cut
  response is the least one, `0` (`rightHalf_cutFrom_zero_zero`).
* A cut request above the value of the interval is answered outside it, so the hypothesis
  `α ≤ V.eval x y` of `cutFrom_spec_of_le` cannot be dropped (`unif_cutFrom_leaves_interval`).
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.SelfridgeConway

namespace MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts

/-- The uniform valuation: the length of the part of a set inside `[0, 1]`. -/
noncomputable def unif : RWValuation where
  measure := volume.restrict (Icc (0 : ℝ) 1)
  probability := ⟨by simp⟩
  supported := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  nullSingleton := inferInstance

/-- Twice the length of the part of a set inside `[1/2, 1]`. -/
noncomputable def rightHalf : RWValuation where
  measure := (volume.restrict (Icc (1 / 2 : ℝ) 1)).withDensity fun _ => 2
  probability := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_const,
      Real.volume_Icc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num⟩
  supported := by
    rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict
      measurableSet_Icc.compl, setLIntegral_const]
    have h : (Icc (0 : ℝ) 1)ᶜ ∩ Icc (1 / 2) 1 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, h3⟩
      exact h1 ⟨by linarith, h3⟩
    rw [h, measure_empty, mul_zero]
  nullSingleton := inferInstance

/-- `unif` values `(x, y]` at its length. -/
theorem unif_eval {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : unif.eval x y = y - x := by
  change (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc x y) = y - x
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hy)), Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]

theorem rightHalf_eval_of_half_le {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    rightHalf.eval x y = 2 * (y - x) := by
  change ((volume.restrict (Icc (1 / 2 : ℝ) 1)).withDensity fun _ => 2).real (Ioc x y) = _
  rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, setLIntegral_const,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx hy)), Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  norm_num

theorem rightHalf_eval_zero_half : rightHalf.eval 0 (1 / 2) = 0 := by
  change ((volume.restrict (Icc (1 / 2 : ℝ) 1)).withDensity fun _ => 2).real (Ioc 0 (1 / 2)) = 0
  rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, setLIntegral_const]
  have h : Ioc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2) 1 = {1 / 2} := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, -⟩
      exact le_antisymm h1 h2
    · rintro rfl
      norm_num
  rw [h, Real.volume_singleton, mul_zero, ENNReal.toReal_zero]

/-- `rightHalf` values `(x, y]` at twice the length of its part above `1/2`. -/
theorem rightHalf_eval {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    rightHalf.eval x y = 2 * (max y (1 / 2) - max x (1 / 2)) := by
  have hlow : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → rightHalf.eval a b = 0 := by
    intro a b ha hab hb
    have h1 := rightHalf.eval_add_eval ha hab
    have h2 := rightHalf.eval_add_eval (ha.trans hab) hb
    rw [rightHalf_eval_zero_half] at h2
    have n1 := eval_nonneg rightHalf 0 a
    have n2 := eval_nonneg rightHalf a b
    have n3 := eval_nonneg rightHalf b (1 / 2)
    linarith
  rcases le_total y (1 / 2) with hy2 | hy2
  · rw [max_eq_right hy2, max_eq_right (hxy.trans hy2), hlow hx hxy hy2]
    ring
  · rcases le_total (1 / 2) x with hx2 | hx2
    · rw [max_eq_left hy2, max_eq_left hx2, rightHalf_eval_of_half_le hx2 hxy hy]
    · rw [max_eq_left hy2, max_eq_right hx2, ← rightHalf.eval_add_eval hx2 hy2,
        hlow hx hx2 le_rfl, rightHalf_eval_of_half_le le_rfl hy2 hy]
      ring

/-- A cut response is pinned down by attaining the target and being least among such points. -/
theorem cutFrom_eq_of (V : RWValuation) {x α c : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hα : α ∈ Icc (0 : ℝ) (V.eval x 1)) (hc : c ∈ Icc x 1) (hval : V.eval x c = α)
    (hmin : ∀ z ∈ Icc x 1, V.eval x z = α → c ≤ z) : cutFrom V x α = c :=
  (isLeast_cutFrom V hx hα).unique ⟨⟨hc, hval⟩, fun z hz => hmin z hz.1 hz.2⟩

/-- `unif` answers `cut(x, α)` with `x + α`. -/
theorem unif_cutFrom {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) (hα1 : α ≤ 1 - x) :
    cutFrom unif x α = x + α := by
  have hx1 : x ≤ 1 := by linarith
  refine cutFrom_eq_of unif ⟨hx, hx1⟩ ⟨hα, by rw [unif_eval hx hx1 le_rfl]; exact hα1⟩
    ⟨by linarith, by linarith⟩ (by rw [unif_eval hx (by linarith) (by linarith)]; ring) ?_
  rintro z ⟨hxz, hz1⟩ hz
  rw [unif_eval hx hxz hz1] at hz
  linarith

/-- `unif` trisects `(x, y]` into three intervals of equal length. -/
theorem unif_trisect {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    trisect₁ unif x y = x + (y - x) / 3 ∧ trisect₂ unif x y = x + 2 * (y - x) / 3 := by
  have h1 : trisect₁ unif x y = x + (y - x) / 3 := by
    unfold trisect₁
    rw [unif_eval hx hxy hy, unif_cutFrom hx (by linarith) (by linarith)]
  refine ⟨h1, ?_⟩
  unfold trisect₂
  rw [h1, unif_eval hx hxy hy, unif_cutFrom (by linarith) (by linarith) (by linarith)]
  ring

/-- `rightHalf` answers `cut(x, α)` with `x + α/2` from a start `x ≥ 1/2`. -/
theorem rightHalf_cutFrom_of_half_le {x α : ℝ} (hx : 1 / 2 ≤ x) (hα : 0 ≤ α)
    (hα1 : α ≤ 2 * (1 - x)) : cutFrom rightHalf x α = x + α / 2 := by
  have hx1 : x ≤ 1 := by linarith
  refine cutFrom_eq_of rightHalf ⟨by linarith, hx1⟩
    ⟨hα, by rw [rightHalf_eval_of_half_le hx hx1 le_rfl]; exact hα1⟩
    ⟨by linarith, by linarith⟩
    (by rw [rightHalf_eval_of_half_le hx (by linarith) (by linarith)]; ring) ?_
  rintro z ⟨hxz, hz1⟩ hz
  rw [rightHalf_eval_of_half_le hx hxz hz1] at hz
  linarith

/-- `rightHalf` answers a positive `cut(0, α)` with `1/2 + α/2`. -/
theorem rightHalf_cutFrom_zero {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    cutFrom rightHalf 0 α = 1 / 2 + α / 2 := by
  refine cutFrom_eq_of rightHalf ⟨le_rfl, zero_le_one⟩
    ⟨hα.le, by rw [rightHalf.eval_zero_one]; exact hα1⟩ ⟨by linarith, by linarith⟩ ?_ ?_
  · rw [rightHalf_eval le_rfl (by linarith) (by linarith), max_eq_left (by linarith),
      max_eq_right (by norm_num)]
    ring
  · rintro z ⟨hz0, hz1⟩ hz
    rw [rightHalf_eval le_rfl hz0 hz1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hz
    rcases le_total z (1 / 2) with h | h
    · rw [max_eq_right h] at hz
      linarith
    · rw [max_eq_left h] at hz
      linarith

/-- `rightHalf` trisects the cake at `2/3` and `5/6`. -/
theorem rightHalf_trisect_cake :
    trisect₁ rightHalf 0 1 = 2 / 3 ∧ trisect₂ rightHalf 0 1 = 5 / 6 := by
  have h1 : trisect₁ rightHalf 0 1 = 2 / 3 := by
    unfold trisect₁
    rw [rightHalf.eval_zero_one, rightHalf_cutFrom_zero (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h1, ?_⟩
  unfold trisect₂
  rw [h1, rightHalf.eval_zero_one, rightHalf_cutFrom_of_half_le (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- **Plateau.** Every point of `[0, 1/2]` is a valid endpoint for `cut(0, 0)` under
`rightHalf`; the cut response is the least one. -/
theorem rightHalf_cutFrom_zero_zero :
    rightHalf.eval 0 (1 / 2) = 0 ∧ cutFrom rightHalf 0 0 = 0 := by
  refine ⟨rightHalf_eval_zero_half, ?_⟩
  refine cutFrom_eq_of rightHalf ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, eval_nonneg _ _ _⟩
    ⟨le_rfl, zero_le_one⟩ (eval_self _ _) ?_
  rintro z ⟨hz, -⟩ -
  exact hz

/-- A request worth more than the interval is answered outside it: `unif` answers
`cut(0, 1/2)` with `1/2`, beyond `y = 1/3`. -/
theorem unif_cutFrom_leaves_interval :
    unif.eval 0 (1 / 3) < 1 / 2 ∧ 1 / 3 < cutFrom unif 0 (1 / 2) := by
  rw [unif_eval le_rfl (by norm_num) (by norm_num),
    unif_cutFrom le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- The pieces of `unif`'s trisection of the cake are `[0, 1/3]`, `(1/3, 2/3]`, `(2/3, 1]`, each
worth `1/3`, and they cover the cake. -/
theorem unif_trisection_cake :
    trisection unif true 0 1 = ⟨true, 0, 1 / 3, 2 / 3, 1⟩ ∧
      (∀ k, unif.measure.real ((trisection unif true 0 1).piece k) = 1 / 3) ∧
      ⋃ k, (trisection unif true 0 1).piece k = Icc 0 1 := by
  obtain ⟨h1, h2⟩ := unif_trisect (x := 0) (y := 1) le_rfl zero_le_one le_rfl
  refine ⟨?_, measureReal_trisection_cake unif, ?_⟩
  · unfold trisection
    rw [h1, h2]
    norm_num
  · rw [ThreePieces.iUnion_piece (trisection_isOrdered unif true le_rfl zero_le_one le_rfl)]
    rfl

end MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts
