/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DyadicCellLocalization
import Mathlib.Tactic.NormNum

/-! # Fixtures for dyadic cell disclosures and Gaussian block localization -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.DyadicCellLocalization
open scoped ENNReal

namespace MathlibExtTest.Probability.DyadicCellLocalization

private def linePoint (x : ℝ) : Coordinate 1 := fun _ ↦ x

private def leftCell : Cell 1 := ⟨1, fun _ ↦ ⟨0, by decide⟩⟩

private def rightCell : Cell 1 := ⟨1, fun _ ↦ ⟨1, by decide⟩⟩

-- The lower endpoint is included, but the outer upper endpoint is not.
example : linePoint (-1 / 2) ∈ (rootCell 1).carrier := by
  norm_num [rootCell_carrier, mem_initialCube, linePoint]

example : linePoint (1 / 2) ∉ (rootCell 1).carrier := by
  rw [rootCell_carrier]
  intro hz
  have h := (mem_initialCube.mp hz (0 : Fin 1)).2
  norm_num [linePoint] at h

-- The shared boundary belongs to the right cell, not the left.
example : linePoint 0 ∈ rightCell.carrier := by
  norm_num [Cell.mem_carrier, linePoint, rightCell]

private theorem zero_not_mem_leftCell : linePoint 0 ∉ leftCell.carrier := by
  intro hz
  have h := (Cell.mem_carrier.mp hz (0 : Fin 1)).2
  have hi : (leftCell.index (0 : Fin 1)).val = 0 := rfl
  have hlevel : leftCell.level = 1 := rfl
  rw [hi, hlevel] at h
  norm_num [linePoint] at h

example : linePoint (1 / 2) ∉ rightCell.carrier := by
  intro hz
  have h := (Cell.mem_carrier.mp hz (0 : Fin 1)).2
  have hi : (rightCell.index (0 : Fin 1)).val = 1 := rfl
  have hlevel : rightCell.level = 1 := rfl
  rw [hi, hlevel] at h
  norm_num [linePoint] at h

private def constantRoot : Disclosure 1 2 2 := fun _ _ _ ↦ rootCell 1

example : ValidDisclosure constantRoot := by
  refine ⟨fun _ ↦ measurable_const, ?_, ?_, ?_⟩
  · intro i
    refine (Set.finite_singleton (rootCell 1)).subset ?_
    rintro _ ⟨_, rfl⟩
    simp [constantRoot]
  · intro i z hz w
    change z ∈ (rootCell 1).carrier ∧ (rootCell 1).carrier ⊆ initialCube 1
    rw [rootCell_carrier]
    exact ⟨hz, fun _ h ↦ h⟩
  · intro i j hij z hz w
    exact fun _ h ↦ h

private def wrongCell : Disclosure 1 2 1 :=
  fun i _ w ↦ if w (Fin.last i.val) = 1 then leftCell else rootCell 1

-- A label is invalid even when the offending history is considered without a law.
example : ¬ ValidDisclosure wrongCell := by
  intro h
  have hz : linePoint 0 ∈ initialCube 1 := by
    norm_num [mem_initialCube, linePoint]
  have hm : linePoint 0 ∈ leftCell.carrier := by
    simpa [wrongCell] using (h.contains 0 (linePoint 0) hz (fun _ ↦ 1)).1
  exact zero_not_mem_leftCell hm

-- No disclosure is evaluated at horizon zero.
example (Q : Disclosure 1 2 0) (z : Coordinate 1) (w : History 2 0) :
    finalLevel Q z w = 0 := rfl

example (rules : Rules 1 2 0) (z : Coordinate 1) (w : History 2 0) :
    historyLikelihood rules z w = 1 := by
  simp [historyLikelihood]

-- With no blocks there is just one history, and the joint law retains the whole cube prior.
example (rules : Rules 1 2 0) :
    experimentLaw rules = (cubePrior 1).map (fun z ↦ (z, fun i ↦ Fin.elim0 i)) := by
  let w : History 2 0 := fun i ↦ Fin.elim0 i
  let : Unique (History 2 0) := ⟨⟨w⟩, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  rw [experimentLaw, Fintype.sum_unique]
  simp [historyLikelihood]
  exact congrArg (fun u : History 2 0 ↦ (cubePrior 1).map (fun z ↦ (z, u)))
    (funext fun i ↦ Fin.elim0 i)

-- The second block sees the second state, while the first sees only the first state.
private def branch : Disclosure 1 2 2 :=
  fun i _ w ↦ if w (Fin.last i.val) = 0 then rootCell 1 else rightCell

private def history : History 2 2 := fun i ↦ i

example : (transcriptMap branch (linePoint 0, history)).2.2 0 = rootCell 1 := rfl

example : (transcriptMap branch (linePoint 0, history)).2.2 1 = rightCell := rfl

example : finalLevel branch (linePoint 0) history = 1 := rfl

-- With one state, the only one-block history has probability one, even with zero rows.
example (rules : Rules 1 1 1) (z : Coordinate 1) :
    historyLikelihood rules z (fun _ ↦ 0) = 1 := by
  have hstate : ({0} : Set (Fin 1)) = Set.univ := by
    ext a
    have ha : a = 0 := Fin.ext (by have := a.isLt; omega)
    simp [ha]
  simp [historyLikelihood, hstate, measure_univ]

-- The volume of the empty product is one, not zero.
example (Q : Cell 0) : volume Q.carrier = 1 := by
  simp [Q.volume_carrier]

example (Q R : Cell 0) (conditionalLaw : Measure (Coordinate 0))
    [IsProbabilityMeasure conditionalLaw] : ¬ Heavy conditionalLaw Q R := by
  intro h
  have hc : R.carrier = Set.univ := by
    ext z
    exact ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ Cell.mem_carrier.mpr (fun i ↦ Fin.elim0 i)⟩
  simpa [hc, measure_univ] using h.2

private def child₂ : Cell 2 := ⟨1, fun _ ↦ ⟨1, by decide⟩⟩

private def grandchild₂ : Cell 2 := ⟨2, fun _ ↦ ⟨2, by decide⟩⟩

private theorem mem_child₂ {z : Coordinate 2} :
    z ∈ child₂.carrier ↔ ∀ i, 0 ≤ z i ∧ z i < (1 / 2 : ℝ) / Real.sqrt 2 := by
  norm_num [Cell.mem_carrier, child₂]

private theorem mem_grandchild₂ {z : Coordinate 2} :
    z ∈ grandchild₂.carrier ↔ ∀ i, 0 ≤ z i ∧ z i < (1 / 4 : ℝ) / Real.sqrt 2 := by
  norm_num [Cell.mem_carrier, grandchild₂]

private theorem childOfRoot : StrictDescendant (rootCell 2) child₂ := by
  refine ⟨by decide, ?_⟩
  rw [rootCell_carrier]
  intro z hz
  rw [mem_initialCube]
  intro i
  have hlo : (-1 / 2 : ℝ) / Real.sqrt 2 ≤ 0 := by
    simpa only [zero_div] using div_le_div_of_nonneg_right
      (by norm_num : (-1 / 2 : ℝ) ≤ 0) (Real.sqrt_nonneg (2 : ℝ))
  exact ⟨hlo.trans (mem_child₂.mp hz i).1, (mem_child₂.mp hz i).2⟩

private theorem grandchildOfChild : StrictDescendant child₂ grandchild₂ := by
  refine ⟨by decide, ?_⟩
  intro z hz
  apply mem_child₂.mpr
  intro i
  obtain ⟨hl, hu⟩ := mem_grandchild₂.mp hz i
  exact ⟨hl, hu.trans_le (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩

private theorem diracHeavy {Q R : Cell 2} (h : StrictDescendant Q R)
    (hz : (0 : Coordinate 2) ∈ R.carrier) :
    Heavy (Measure.dirac (0 : Coordinate 2)) Q R := by
  refine ⟨h, ?_⟩
  have hm : Measure.dirac (0 : Coordinate 2) R.carrier = 1 := by
    simp [Measure.dirac_apply' _ R.measurableSet_carrier, hz]
  rw [hm, ENNReal.toReal_one]
  exact heavyThreshold_lt_one (by decide) (Nat.sub_pos_of_lt h.1)

private theorem zero_mem_grandchild₂ : (0 : Coordinate 2) ∈ grandchild₂.carrier := by
  refine mem_grandchild₂.mpr fun _ ↦ ⟨le_rfl, ?_⟩
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

-- The child is first-heavy, but its heavy grandchild is not.
example : FirstHeavy (Measure.dirac (0 : Coordinate 2)) (rootCell 2) child₂ := by
  refine ⟨diracHeavy childOfRoot (grandchildOfChild.2 zero_mem_grandchild₂), ?_⟩
  intro E hE hHeavy
  have h₀ : 0 < E.level := hHeavy.1.1
  have h₁ : E.level < 1 := hE.1
  omega

example : Heavy (Measure.dirac (0 : Coordinate 2)) (rootCell 2) grandchild₂ ∧
    ¬ FirstHeavy (Measure.dirac (0 : Coordinate 2)) (rootCell 2) grandchild₂ := by
  have h : StrictDescendant (rootCell 2) grandchild₂ :=
    ⟨childOfRoot.1.trans grandchildOfChild.1, fun _ hz ↦
      childOfRoot.2 (grandchildOfChild.2 hz)⟩
  refine ⟨diracHeavy h zero_mem_grandchild₂, ?_⟩
  intro hfirst
  exact hfirst.2 child₂ grandchildOfChild
    (diracHeavy childOfRoot (grandchildOfChild.2 zero_mem_grandchild₂))

end MathlibExtTest.Probability.DyadicCellLocalization
