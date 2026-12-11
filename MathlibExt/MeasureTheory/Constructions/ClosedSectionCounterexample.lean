/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import MathlibExt.MeasureTheory.Measure.VitaliNonmeasurable

/-!
# Closed sections do not imply product measurability

Place a non-Borel subset of the line on the diagonal of the plane. Sections see no more than
a singleton, whereas restriction to the diagonal recovers the entire original set.
-/

public section

open MeasureTheory Set

namespace MeasureTheory

/-- **Measurability of a set embedded in the diagonal.**
Suppose the diagonal of a measurable space $X$ belongs to the product σ-algebra of $X^2$.
For $A\subseteq X$, the set of pairs $(x,x)$ with $x\in A$ is product measurable exactly
when $A$ is measurable in $X$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5A, Exercises 2–3,
p. 128, https://measure.axler.net/; the equivalence for spaces with measurable diagonal is
derived here using the diagonal trace. -/
theorem measurableSet_diagonalImage_iff {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (A : Set X) : MeasurableSet ((fun x ↦ (x, x)) '' A) ↔ MeasurableSet A := by
  constructor
  · intro h
    have hinj : Function.Injective (fun x : X ↦ (x, x)) := fun _ _ e ↦ congrArg Prod.fst e
    simpa [hinj.preimage_image] using h.preimage (measurable_id.prodMk measurable_id)
  · intro h
    have e : (fun x ↦ (x, x)) '' A = Prod.fst ⁻¹' A ∩ diagonal X := by
      ext ⟨x, y⟩
      simp [diagonal]; aesop
    exact e ▸ (h.preimage measurable_fst).inter measurableSet_diagonal

private lemma closed_diagonal_section {E : Set (ℝ × ℝ)} (h : E ⊆ diagonal ℝ) (x : ℝ) :
    IsClosed (Prod.mk x ⁻¹' E) ∧ IsClosed ((fun y ↦ (y, x)) ⁻¹' E) := by
  by_cases hx : (x, x) ∈ E
  · have h₁ : Prod.mk x ⁻¹' E = {x} := by
      ext y
      exact ⟨fun hy ↦ (h hy : x = y).symm, fun hy ↦ by simpa [mem_singleton_iff.mp hy] using hx⟩
    have h₂ : (fun y ↦ (y, x)) ⁻¹' E = {x} := by
      ext y
      exact ⟨fun hy ↦ (h hy : y = x), fun hy ↦ by simpa [mem_singleton_iff.mp hy] using hx⟩
    simp [h₁, h₂]
  · have h₁ : Prod.mk x ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      obtain rfl : x = y := h hy
      exact hx hy
    have h₂ : (fun y ↦ (y, x)) ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      obtain rfl : y = x := h hy
      exact hx hy
    simp [h₁, h₂]

/-- **A planar null set with closed sections that is not Borel.**
There exists a subset $E$ of the diagonal in $\mathbb R^2$ with Lebesgue outer measure zero
that is not Borel. For every $x\in\mathbb R$, both $\{y:(x,y)\in E\}$ and $\{y:(y,x)\in E\}$
are closed subsets of the real line.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5A, Exercise 3,
p. 128, https://measure.axler.net/; the exercise asks for Borel sections of a non-product-Borel
set. Closed sections and zero planar outer measure are obtained here by the diagonal
construction. -/
theorem exists_not_borel_closed_sections_volume_zero :
    ∃ E : Set (ℝ × ℝ), E ⊆ diagonal ℝ ∧ ¬MeasurableSet E ∧ volume E = 0 ∧
      ∀ x : ℝ, IsClosed (Prod.mk x ⁻¹' E) ∧ IsClosed ((fun y ↦ (y, x)) ⁻¹' E) := by
  obtain ⟨A, hA⟩ := vitali_nonmeasurable
  let E := (fun x : ℝ ↦ (x, x)) '' A
  have h : E ⊆ diagonal ℝ := by rintro _ ⟨x, _, rfl⟩; rfl
  have hν : volume (diagonal ℝ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_diagonal]
    have hsec (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by ext; simp [diagonal, eq_comm]
    simp [hsec]
  exact ⟨E, h, fun hm ↦ hA (((measurableSet_diagonalImage_iff A).mp hm).nullMeasurableSet),
    measure_mono_null h hν, closed_diagonal_section h⟩

/-- **Borel coordinate sections do not ensure product measurability.**
There is a set $E\subseteq\mathbb R\times\mathbb R$ outside the product Borel σ-algebra such
that for each $a\in\mathbb R$, the sets $\{y:(a,y)\in E\}$ and $\{y:(y,a)\in E\}$ both
belong to the Borel σ-algebra on $\mathbb R$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5A, Exercise 3,
p. 128, https://measure.axler.net/. -/
theorem exists_not_measurableSet_measurable_sections :
    ∃ E : Set (ℝ × ℝ), ¬MeasurableSet E ∧ ∀ a : ℝ,
      MeasurableSet (Prod.mk a ⁻¹' E) ∧ MeasurableSet ((fun y ↦ (y, a)) ⁻¹' E) := by
  obtain ⟨E, _, hn, _, hs⟩ := exists_not_borel_closed_sections_volume_zero
  exact ⟨E, hn, fun a ↦ ⟨(hs a).1.measurableSet, (hs a).2.measurableSet⟩⟩

/-- **A separately Borel function that is not jointly Borel.**
There is a function $f:\mathbb R^2\to\mathbb R$ taking only the values $0,1$, both of whose
one-variable sections are Borel measurable at every choice of the fixed coordinate. It is not
Borel measurable on the plane, even though it equals zero Lebesgue-almost everywhere there.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5A, Exercise 3,
p. 128, https://measure.axler.net/; the function statement and almost-everywhere vanishing
are derived here by taking the indicator of a null non-Borel set with closed sections. -/
theorem exists_separately_measurable_not_measurable_ae_zero :
    ∃ f : ℝ × ℝ → ℝ, (∀ p, f p = 0 ∨ f p = 1) ∧ (∀ x : ℝ, Measurable (fun y ↦ f (x, y))) ∧
      (∀ x : ℝ, Measurable (fun y ↦ f (y, x))) ∧ ¬Measurable f ∧ f =ᵐ[volume] 0 := by
  obtain ⟨E, _, hn, hν, hsec⟩ := exists_not_borel_closed_sections_volume_zero
  let f := E.indicator (fun _ ↦ (1 : ℝ))
  refine ⟨f, fun p ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun h ↦ hn ((measurable_indicator_const_iff 1).mp h), ?_⟩
  · by_cases h : p ∈ E <;> simp [f, h]
  · exact (measurable_const.indicator (hsec x).1.measurableSet :
      Measurable ((Prod.mk x ⁻¹' E).indicator (fun _ ↦ (1 : ℝ))))
  · exact (measurable_const.indicator (hsec x).2.measurableSet :
      Measurable (((fun y ↦ (y, x)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ))))
  · have hAE : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ E := by simpa [ae_iff] using hν
    filter_upwards [hAE] with p hp
    exact indicator_of_notMem hp _

end MeasureTheory
