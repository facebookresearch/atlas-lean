/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import MathlibExt.MeasureTheory.Measure.VitaliNonmeasurable

/-!
# Section suprema and measurable projections

For a function on a product, the strict superlevel sets of its section supremum are the
projections of the corresponding strict superlevel sets of the function. In the opposite
direction, an indicator suffices to recover the projection of an arbitrary measurable set.
-/

public section

open Set MeasureTheory

namespace MeasureTheory

private lemma indicator_sup_pos {X Y : Type*} [Nonempty Y] (s : Set (X × Y)) (x : X) :
    0 < ⨆ y, s.indicator (fun _ ↦ (1 : ℝ)) (x, y) ↔ x ∈ Prod.fst '' s := by
  classical
  have hb : BddAbove (range fun y ↦ s.indicator (fun _ ↦ (1 : ℝ)) (x, y)) := by
    refine ⟨1, ?_⟩; rintro _ ⟨y, rfl⟩; by_cases h : (x, y) ∈ s <;> simp [h]
  rw [lt_ciSup_iff hb]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), by_contra fun h ↦ by simp [h] at hy, rfl⟩
  · rintro ⟨⟨_, y⟩, hy, rfl⟩
    exact ⟨y, by simp [indicator_of_mem hy]⟩

/-- **Measurable projections are equivalent to measurable bounded section suprema.**
For measurable spaces $X,Y$ with $Y$ nonempty, every product-measurable set has a measurable
projection on $X$ if and only if every product-measurable real function bounded above on each
vertical section has a measurable section supremum on $X$.

Source: derived here. The question about a nonnegative function with finite section suprema is
posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§11.4, Exercise 11.3, p. 97, https://bass.math.uconn.edu/. The hint on p. 433 uses a diagonal
indicator for the counterexample; the equivalence for arbitrary products is derived here. -/
theorem measurable_projections_iff_measurable_section_suprema {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] :
    (∀ s : Set (X × Y), MeasurableSet s → MeasurableSet (Prod.fst '' s)) ↔
      ∀ F : X × Y → ℝ, Measurable F → (∀ x, BddAbove (range fun y ↦ F (x, y))) →
        Measurable (fun x ↦ ⨆ y, F (x, y)) := by
  constructor
  · intro h F hF hb
    refine measurable_of_Ioi fun t ↦ ?_
    have he : (fun x ↦ ⨆ y, F (x, y)) ⁻¹' Ioi t = Prod.fst '' (F ⁻¹' Ioi t) := by
      ext x
      change t < ⨆ y, F (x, y) ↔ _
      rw [lt_ciSup_iff (hb x)]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨(x, y), hy, rfl⟩, fun ⟨⟨_, y⟩, hy, rfl⟩ ↦ ⟨y, hy⟩⟩
    rw [he]; exact h _ (hF measurableSet_Ioi)
  · intro h s hs
    classical
    let F := s.indicator (fun _ ↦ (1 : ℝ))
    have hf : Measurable F := measurable_const.indicator hs
    have hum : Measurable (fun x ↦ ⨆ y, F (x, y)) := h F hf fun x ↦ by
      refine ⟨1, ?_⟩; rintro _ ⟨y, rfl⟩; by_cases hy : (x, y) ∈ s <;> simp [F, hy]
    exact (show (fun x ↦ ⨆ y, F (x, y)) ⁻¹' Ioi 0 = Prod.fst '' s from
      ext fun x ↦ indicator_sup_pos s x) ▸ hum measurableSet_Ioi

/-- **Diagonal indicators can represent every set as a section supremum.**
Give the nonempty measurable space $X$ a second copy with the full power-set σ-algebra.
Assume equality is measurable on $X\times X$ with the original σ-algebras. For any subset
$S$ of $X$, there is a product-measurable function on the mixed product, with values zero
and one, whose supremum in its second argument is the indicator of $S$.

Source: the construction comes from the hint on p. 433 for the question posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4, Exercise 11.3,
p. 97, https://bass.math.uconn.edu/. The hint uses two copies of the unit interval; the
representation for arbitrary subsets of spaces with measurable equality is derived here. -/
theorem exists_diagonal_indicator_section_supremum {X : Type*} [m : MeasurableSpace X]
    [MeasurableEq X] [Nonempty X] (s : Set X) :
    ∃ F : X × X → ℝ, @Measurable _ _ (m.prod ⊤) _ F ∧ (∀ z, F z = 0 ∨ F z = 1) ∧
      ∀ x, (⨆ y, F (x, y)) = s.indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  let D : Set (X × X) := {z | z.1 = z.2} ∩ Prod.snd ⁻¹' s
  have hfst : @Measurable _ _ (m.prod ⊤) m (Prod.fst : X × X → X) := @measurable_fst X X m ⊤
  have hsnd : @Measurable _ _ (m.prod ⊤) ⊤ (Prod.snd : X × X → X) := @measurable_snd X X m ⊤
  have hD : @MeasurableSet _ (m.prod ⊤) D :=
    (measurableSet_eq_fun hfst ((measurable_id.mono le_top le_rfl).comp hsnd)).inter
      (hsnd MeasurableSpace.measurableSet_top)
  let F := D.indicator (fun _ ↦ (1 : ℝ))
  have hval (z) : F z = 0 ∨ F z = 1 := by by_cases hz : z ∈ D <;> simp [F, hz]
  refine ⟨F, measurable_const.indicator hD, hval, fun x ↦ ?_⟩
  have hle (y : X) : F (x, y) ≤ 1 := by rcases hval (x, y) with h | h <;> simp [h]
  have hb : BddAbove (range fun y ↦ F (x, y)) := ⟨1, forall_mem_range.mpr hle⟩
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    apply le_antisymm (ciSup_le hle)
    have hxy : (x, x) ∈ D := ⟨rfl, hx⟩
    simpa only [F, indicator_of_mem hxy] using le_ciSup hb x
  · have hz (y : X) : F (x, y) = 0 := by
      apply indicator_of_notMem
      rintro ⟨hxy, hy⟩
      change x = y at hxy
      exact hx (hxy.symm ▸ (show y ∈ s from hy))
    simp [hx, hz]

/-- **A nonnegative jointly measurable function can have a nonmeasurable finite section supremum.**
There is a zero-one function on the product of two copies of the real line, with the Borel
σ-algebra on the first and the power-set σ-algebra on the second, which is jointly measurable
but whose supremum in the second coordinate is not Borel measurable. Every section is bounded
by one, so none of the suprema is infinite.

Source: the counterexample question is posed as an exercise in Richard F. Bass, *Real Analysis
for Graduate Students*, version 5.0, §11.4, Exercise 11.3, p. 97, https://bass.math.uconn.edu/.
The hint on p. 433 uses a diagonal cut by a non-Borel set on the unit interval. Here the same
construction is applied to a non-Lebesgue-measurable subset of the line. -/
theorem exists_bounded_measurable_nonmeasurable_section_supremum :
    ∃ F : ℝ × ℝ → ℝ, @Measurable _ _ ((borel ℝ).prod ⊤) _ F ∧ (∀ z, F z = 0 ∨ F z = 1) ∧
      ¬Measurable (fun x ↦ ⨆ y, F (x, y)) := by
  obtain ⟨s, hs⟩ := vitali_nonmeasurable
  obtain ⟨F, hm, hv, hF⟩ := exists_diagonal_indicator_section_supremum s
  refine ⟨F, hm, hv, fun h ↦ hs ?_⟩
  have he : (fun x ↦ ⨆ y, F (x, y)) ⁻¹' {1} = s := by
    classical
    ext x; by_cases hx : x ∈ s <;> simp [hF, hx]
  exact (he ▸ h (measurableSet_singleton 1)).nullMeasurableSet

end MeasureTheory
