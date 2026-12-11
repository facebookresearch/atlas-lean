/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CompactChart.Induction
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Refinement of two proper interval charts and induction on disconnected convex unions -/

open Set Topology AlgebraicTopology.CompactChart

private abbrev K : Set ℝ := Icc 0 1
private def U : Bool → Set ℝ
  | false => Ioo (-1) 1
  | true => Ioo 0 2
private abbrev e (i : Bool) := (Subtype.val : U i → ℝ)

private lemma cover : K ⊆ ⋃ i, range (e i) := by
  intro x hx
  by_cases h : x < 1
  · exact mem_iUnion.mpr ⟨false, ⟨x, (show -1 < x by linarith [hx.1]), h⟩, rfl⟩
  · exact mem_iUnion.mpr ⟨true, ⟨x, (show 0 < x by linarith), (show x < 2 by linarith [hx.2])⟩, rfl⟩

-- Neither chart contains K. The relative interiors of the selected compact images
-- must actually overlap, not merely cover disjoint parts of the interval.
example : ∃ C : (i : Bool) → Set (U i), (∀ i, IsCompact (C i)) ∧
    (⋃ i, e i '' C i) = K ∧ ∃ x : K, ∀ i, x ∈ interior (Subtype.val ⁻¹' (e i '' C i) : Set K) := by
  have he (i : Bool) : IsOpenEmbedding (e i) := by
    cases i <;> exact isOpen_Ioo.isOpenEmbedding_subtypeVal
  obtain ⟨t, c, hc, hu, hi⟩ := exists_chart_pieces isCompact_Icc e he cover
  let left : K := ⟨0, le_rfl, zero_le_one⟩
  let right : K := ⟨1, zero_le_one, le_rfl⟩
  have left_in (i : t) (h : left ∈ interior (Subtype.val ⁻¹' (e i '' c i) : Set K)) :
      i.val = false := by
    have hl : (0 : ℝ) ∈ U i := by
      obtain ⟨z, _, hz⟩ := (interior_subset h : left ∈ Subtype.val ⁻¹' (e i '' c i))
      change z.val = 0 at hz
      exact hz ▸ z.property
    cases h' : i.val <;> simp_all [U]
  have right_in (i : t) (h : right ∈ interior (Subtype.val ⁻¹' (e i '' c i) : Set K)) :
      i.val = true := by
    have hr : (1 : ℝ) ∈ U i := by
      obtain ⟨z, _, hz⟩ := (interior_subset h : right ∈ Subtype.val ⁻¹' (e i '' c i))
      change z.val = 1 at hz
      exact hz ▸ z.property
    cases h' : i.val <;> simp_all [U]
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hi.ge (mem_univ left))
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hi.ge (mem_univ right))
  have hboth (i : Bool) : i ∈ t := by
    cases i
    · exact left_in l hl ▸ l.property
    · exact right_in r hr ▸ r.property
  let C (i : Bool) := c ⟨i, hboth i⟩
  let O (i : Bool) := interior (Subtype.val ⁻¹' (e i '' C i) : Set K)
  have hv : (univ : Set K) ⊆ O false ∪ O true := by
    intro x _
    obtain ⟨⟨i, him⟩, hx⟩ := mem_iUnion.mp (hi.ge (mem_univ x))
    cases i
    · exact Or.inl hx
    · exact Or.inr hx
  have pr : IsPreconnected (univ : Set K) := by
    have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_univ
  have hl' : left ∈ O false := by
    change left ∈ O l.val at hl
    rwa [left_in l hl] at hl
  have hr' : right ∈ O true := by
    change right ∈ O r.val at hr
    rwa [right_in r hr] at hr
  obtain ⟨x, _, hx₀, hx₁⟩ := pr _ _ isOpen_interior isOpen_interior hv ⟨left, trivial, hl'⟩
    ⟨right, trivial, hr'⟩
  refine ⟨C, fun i => hc _, ?_, x, fun i => by cases i <;> assumption⟩
  apply Eq.trans _ hu
  exact Subset.antisymm
    (iUnion_subset fun i => subset_iUnion (fun j : t => e j '' c j) ⟨i, hboth i⟩)
    (iUnion_subset fun i => subset_iUnion (fun j : Bool => e j '' C j) i.val)

-- Inclusion–exclusion needs the intersection value: agreeing on intervals then forces
-- two integer valuations to agree on any finite union of intervals, including ones with gaps.
example {ι : Type*} (t : Finset ι) (a b : ι → ℝ) (m n : Set ℝ → ℤ)
    (h₀ : m ∅ = n ∅) (hab : ∀ l r : ℝ, m (Icc l r) = n (Icc l r))
    (hm : ∀ A B, IsCompact A → IsCompact B → m (A ∪ B) + m (A ∩ B) = m A + m B)
    (hn : ∀ A B, IsCompact A → IsCompact B → n (A ∪ B) + n (A ∩ B) = n A + n B) :
    m (⋃ i ∈ t, Icc (a i) (b i)) = n (⋃ i ∈ t, Icc (a i) (b i)) := by
  let C (i : ι) := Icc (a i) (b i)
  let P (s : Set ℝ) := m s = n s
  have hh : P (id '' (⋃ i ∈ t, C i)) := of_convex_chart_union ℝ id continuous_id
    Function.injective_id t C (fun _ _ => ⟨isCompact_Icc, convex_Icc _ _⟩) P h₀
    (fun D hd hc _ => by
      rw [Set.image_id]; rcases D.eq_empty_or_nonempty with rfl | h
      · exact h₀
      · rw [eq_Icc_of_connected_compact ⟨h, Real.convex_iff_isPreconnected.mp hc⟩ hd]
        exact hab _ _) (fun A B hA hB _ _ h₁ h₂ hi => by
      have e := hm A B hA hB
      have e' := hn A B hA hB
      dsimp only [P] at h₁ h₂ hi ⊢
      omega)
  simpa only [Set.image_id] using hh
