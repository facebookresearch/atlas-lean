/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayCuts
public import MathlibExtTest.GameTheory.FairDivision.CutAndChoose
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for cuts inside an interval and equal trisections

The two concrete valuations of the cut-and-choose tests, imported from there: `unif`, the length
of the part of a set inside `[0, 1]`, and `rightHalf`, twice the length of the part inside
`[1/2, 1]`. Their evaluation queries have closed forms (`unif_eval`, `rightHalf_eval`), from which
the cut responses follow by the leastness of a Robertson–Webb cut (`cutFrom_eq_of`). The closed
forms, cut responses, trisections and the provenance check used by the later Selfridge–Conway
tests are the only public declarations here.

* The generic evaluation and cut facts are reachable by dot notation on any valuation, and
  `RWValuation.eval_mono_right` needs no order between the two left points
  (`eval_mono_right_reversed`).
* Both trisection points of any valuation are answers of `RWValuation.cut`
  (`trisection_points_eq_cut`).

* `unif` trisects any interval into equal lengths (`unif_trisect`); `rightHalf` trisects the cake
  at `2/3` and `5/6` (`rightHalf_trisect_cake`), so its first piece `[0, 2/3]` is the longest.
* On the plateau `[0, 1/2]` of `rightHalf`, every point is a valid answer to `cut(0, 0)`; the cut
  response is the least one, `0` (`rightHalf_cutFrom_zero_zero`).
* A cut request above the value of the interval is answered outside it, so the hypothesis
  `α ≤ V.eval x y` of `RWValuation.cutFrom_spec_of_le` cannot be dropped
  (`unif_cutFrom_leaves_interval`).
-/

open MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.SelfridgeConway
open MathlibExtTest.GameTheory.FairDivision.CutAndChoose

namespace MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts

/-- `unif` values `(x, y]` at its length. -/
public theorem unif_eval {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    unif.eval x y = y - x := by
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

/-- `rightHalf` values `(x, y]` at twice the length of its part above `1/2`. -/
public theorem rightHalf_eval {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    rightHalf.eval x y = 2 * (max y (1 / 2) - max x (1 / 2)) := by
  have hlow : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → rightHalf.eval a b = 0 := by
    intro a b ha hab hb
    have h1 := rightHalf.eval_add_eval ha hab
    have h2 := rightHalf.eval_add_eval (ha.trans hab) hb
    rw [rightHalf_eval_zero_half] at h2
    have n1 := rightHalf.eval_nonneg 0 a
    have n2 := rightHalf.eval_nonneg a b
    have n3 := rightHalf.eval_nonneg b (1 / 2)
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
    (hmin : ∀ z ∈ Icc x 1, V.eval x z = α → c ≤ z) : V.cutFrom x α = c :=
  (V.isLeast_cutFrom hx hα).unique ⟨⟨hc, hval⟩, fun z hz => hmin z hz.1 hz.2⟩

/-- `unif` answers `cut(x, α)` with `x + α`. -/
public theorem unif_cutFrom {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) (hα1 : α ≤ 1 - x) :
    unif.cutFrom x α = x + α := by
  have hx1 : x ≤ 1 := by linarith
  refine cutFrom_eq_of unif ⟨hx, hx1⟩ ⟨hα, by rw [unif_eval hx hx1 le_rfl]; exact hα1⟩
    ⟨by linarith, by linarith⟩ (by rw [unif_eval hx (by linarith) (by linarith)]; ring) ?_
  rintro z ⟨hxz, hz1⟩ hz
  rw [unif_eval hx hxz hz1] at hz
  linarith

/-- `unif` trisects `(x, y]` into three intervals of equal length. -/
public theorem unif_trisect {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    trisect₁ unif x y = x + (y - x) / 3 ∧ trisect₂ unif x y = x + 2 * (y - x) / 3 := by
  have h1 : trisect₁ unif x y = x + (y - x) / 3 := by
    unfold trisect₁
    rw [unif_eval hx hxy hy, unif_cutFrom hx (by linarith) (by linarith)]
  refine ⟨h1, ?_⟩
  unfold trisect₂
  rw [h1, unif_eval hx hxy hy, unif_cutFrom (by linarith) (by linarith) (by linarith)]
  ring

/-- `rightHalf` answers `cut(x, α)` with `x + α/2` from a start `x ≥ 1/2`. -/
public theorem rightHalf_cutFrom_of_half_le {x α : ℝ} (hx : 1 / 2 ≤ x) (hα : 0 ≤ α)
    (hα1 : α ≤ 2 * (1 - x)) : rightHalf.cutFrom x α = x + α / 2 := by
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
    rightHalf.cutFrom 0 α = 1 / 2 + α / 2 := by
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
public theorem rightHalf_trisect_cake :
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
    rightHalf.eval 0 (1 / 2) = 0 ∧ rightHalf.cutFrom 0 0 = 0 := by
  refine ⟨rightHalf_eval_zero_half, ?_⟩
  refine cutFrom_eq_of rightHalf ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, rightHalf.eval_nonneg _ _⟩
    ⟨le_rfl, zero_le_one⟩ (rightHalf.eval_self _) ?_
  rintro z ⟨hz, -⟩ -
  exact hz

/-- A request worth more than the interval is answered outside it: `unif` answers
`cut(0, 1/2)` with `1/2`, beyond `y = 1/3`. -/
theorem unif_cutFrom_leaves_interval :
    unif.eval 0 (1 / 3) < 1 / 2 ∧ 1 / 3 < unif.cutFrom 0 (1 / 2) := by
  rw [unif_eval le_rfl (by norm_num) (by norm_num),
    unif_cutFrom le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- The pieces of `unif`'s trisection of the cake are `[0, 1/3]`, `(1/3, 2/3]`, `(2/3, 1]`, each
worth `1/3`, and they cover the cake. -/
public theorem unif_trisection_cake :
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

/-! ### Import, visibility and provenance checks -/

/-- The generic evaluation facts are available by dot notation on any valuation. -/
example (V : RWValuation) (x y z : ℝ) (h : y ≤ z) :
    0 ≤ V.eval x y ∧ V.eval x x = 0 ∧ V.eval x y ≤ V.eval x z :=
  ⟨V.eval_nonneg x y, V.eval_self x, V.eval_mono_right h⟩

/-- `RWValuation.eval_mono_right` needs no order between the left points: here the left interval
`(1/2, 1/4]` is empty. -/
theorem eval_mono_right_reversed :
    unif.eval (1 / 2) (1 / 4) = 0 ∧ unif.eval (1 / 2) (1 / 4) ≤ unif.eval (1 / 2) 1 := by
  refine ⟨?_, unif.eval_mono_right (by norm_num)⟩
  change unif.measure.real (Ioc (1 / 2) (1 / 4)) = 0
  rw [Ioc_eq_empty (by norm_num), measureReal_empty]

/-- **Query provenance.** For any valuation, both trisection points are answers of the
Robertson–Webb cut query `RWValuation.cut`: the first from `x`, the second from the first. -/
public theorem trisection_points_eq_cut (V : RWValuation) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) :
    (∃ hx hα, trisect₁ V x y = V.cut x (V.eval x y / 3) hx hα) ∧
      ∃ hx hα, trisect₂ V x y = V.cut (trisect₁ V x y) (V.eval x y / 3) hx hα := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := trisect_spec V hx0 hxy hy1
  have ht := V.eval_nonneg x y
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
  have hα : V.eval x y / 3 ∈ Icc (0 : ℝ) (V.eval x 1) :=
    ⟨by positivity, by linarith [V.eval_mono_right (x := x) hy1]⟩
  have hx' : trisect₁ V x y ∈ Icc (0 : ℝ) 1 := ⟨hx0.trans h1, h2.trans (h3.trans hy1)⟩
  have hα' : V.eval x y / 3 ∈ Icc (0 : ℝ) (V.eval (trisect₁ V x y) 1) :=
    ⟨by positivity, by rw [← h5]; exact V.eval_mono_right (h3.trans hy1)⟩
  exact ⟨⟨hx, hα, V.cutFrom_eq_cut hx hα⟩, ⟨hx', hα', V.cutFrom_eq_cut hx' hα'⟩⟩

end MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts
