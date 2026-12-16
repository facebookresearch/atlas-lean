/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw

/-! # Conditional laws after a countable choice of cut -/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace ProbabilityTheory

-- A selection event is the disjoint union obtained by specifying the selected index.
lemma select_preimage_inter {Ω J E : Type*} (cut : Ω → J) (V : J → Ω → E)
    (B : Set Ω) (A : Set E) :
    B ∩ (fun ω ↦ V (cut ω) ω) ⁻¹' A = ⋃ i, (B ∩ {ω | cut ω = i}) ∩ V i ⁻¹' A := by
  ext ω
  constructor
  · rintro ⟨hB, hA⟩
    exact mem_iUnion.mpr ⟨cut ω, ⟨hB, rfl⟩, hA⟩
  · intro h
    obtain ⟨i, ⟨hB, hi⟩, hA⟩ := mem_iUnion.mp h
    change cut ω = i at hi
    subst i
    exact ⟨hB, hA⟩

lemma measurable_select_countable {Ω J E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable J] (cut : Ω → J) (V : J → Ω → E)
    (hc : ∀ j, MeasurableSet {ω | cut ω = j}) (hV : ∀ j, Measurable (V j)) :
    Measurable (fun ω ↦ V (cut ω) ω) := by
  intro A hA
  have he := select_preimage_inter cut V Set.univ A
  simp only [univ_inter] at he
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hc j).inter (hV j hA)

/-- **Factoring a measure over a countable choice of maps.** Let $P$ be a measure and $B$ a
measurable event. Let a selector $c$ take values in a countable set, with each fiber $\{c=j\}$
measurable, and let the maps $V_j$ be measurable into the same measurable space with measure
$\mu$. If $P(B\cap\{c=j\}\cap\{V_j\in A\})=P(B\cap\{c=j\})\mu(A)$ for every $j$ and every
measurable $A$, then $P(B\cap\{V_{c}\in A\})=P(B)\mu(A)$. No positive-mass slice is required.

Source: derived here by countable additivity on the slices of $B$. -/
theorem measure_select_countable_factor {Ω J E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Countable J] {P : Measure Ω} {μ : Measure E} (cut : Ω → J) (V : J → Ω → E)
    (hcut : ∀ i, MeasurableSet {ω | cut ω = i}) (hV : ∀ i, Measurable (V i))
    {B : Set Ω} (hB : MeasurableSet B)
    (hfactor : ∀ i A, MeasurableSet A →
      P ((B ∩ {ω | cut ω = i}) ∩ V i ⁻¹' A) = P (B ∩ {ω | cut ω = i}) * μ A)
    {A : Set E} (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ V (cut ω) ω) ⁻¹' A) = P B * μ A := by
  let D (i : J) : Set Ω := B ∩ {ω | cut ω = i}
  have hD (i : J) : MeasurableSet (D i) := hB.inter (hcut i)
  have hd : Pairwise (Disjoint on D) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj ↦ hij (hi.2.symm.trans hj.2)
  have hdis : Pairwise (Disjoint on fun i ↦ D i ∩ V i ⁻¹' A) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj ↦ (disjoint_left.mp (hd hij) hi.1) hj.1
  have hcover : (⋃ i, D i) = B := by
    ext ω
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hi.1
    · intro h
      exact mem_iUnion.mpr ⟨cut ω, h, rfl⟩
  rw [select_preimage_inter, measure_iUnion hdis (fun i ↦ (hD i).inter (hV i hA))]
  change (∑' i, P (D i ∩ V i ⁻¹' A)) = P B * μ A
  simp_rw [show ∀ i, P (D i ∩ V i ⁻¹' A) = P (D i) * μ A from fun i ↦ hfactor i A hA]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hd hD, hcover]

end ProbabilityTheory
