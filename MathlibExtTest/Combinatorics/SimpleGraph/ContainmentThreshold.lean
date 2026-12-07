/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ContainmentThreshold

/-! Tests for the containment and expected copy counts in the binomial random graph. -/

open MeasureTheory unitInterval

namespace SimpleGraph

-- The measurable embedding into edge sets gives measurable singletons for the finite host.
local instance : MeasurableSingletonClass (SimpleGraph (Fin 2)) where
  measurableSet_singleton G := by
    have h : edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 (Fin 2)))) = {G} := by
      ext K
      simp
    rw [← h]
    exact measurable_edgeSet (measurableSet_singleton _)

-- The unique spanning edgeless subgraph of the complete graph counts even though it is not induced.
example : binomialExpectedCopies 2 1 (⊥ : SimpleGraph (Fin 2)) = 1 := by
  rw [binomialExpectedCopies, binomialRandom_one, integral_dirac]
  simp

example : binomialContainmentProbability 2 1 (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have h : (⊤ : SimpleGraph (Fin 2)) ⊑ (⊤ : SimpleGraph (Fin 2)) := .refl _
  rw [binomialContainmentProbability, binomialRandom_one, measureReal_def, Measure.dirac_apply']
  · simp [h]
  · exact (Set.to_countable _).measurableSet

-- With retention probability zero a nonempty graph cannot appear.
example : binomialContainmentProbability 2 0 (⊤ : SimpleGraph (Fin 2)) = 0 := by
  have h : ¬ (⊤ : SimpleGraph (Fin 2)) ⊑ (⊥ : SimpleGraph (Fin 2)) := by
    rintro ⟨e⟩
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by
      change (0 : Fin 2) ≠ 1
      decide
    exact e.toHom.map_adj hadj
  rw [binomialContainmentProbability, binomialRandom_zero, measureReal_def, Measure.dirac_apply']
  · simp [h]
  · exact (Set.to_countable _).measurableSet

private lemma completeGraph_contained_iff {G : SimpleGraph (Fin 2)} :
    (⊤ : SimpleGraph (Fin 2)) ⊑ G ↔ G = ⊤ := by
  constructor
  · rintro ⟨f⟩
    have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.1 f.injective).2
    rw [eq_top_iff]
    intro x y hxy
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    have hab : a ≠ b := fun h => hxy.ne (by rw [h])
    exact f.toHom.map_adj (by simpa using hab)
  · rintro rfl
    exact .refl _

private lemma twoVertexCompleteEdgeCount : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  simp

-- The single possible edge occurs at its retention probability, not just at `p = 0` and `1`.
private lemma twoVertexContainment (p : I) :
    binomialContainmentProbability 2 p (⊤ : SimpleGraph (Fin 2)) = p := by
  have hS : {G : SimpleGraph (Fin 2) | 0 < G.copyCount (⊤ : SimpleGraph (Fin 2))} = {⊤} := by
    ext G
    simp [copyCount_pos, completeGraph_contained_iff]
  rw [binomialContainmentProbability, hS, measureReal_def, binomialRandom_singleton,
    twoVertexCompleteEdgeCount]
  simp

example : containmentThreshold 2 (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by
  have h : Subtype.val ''
      {p : I | (1 / 2 : ℝ) ≤ binomialContainmentProbability 2 p (⊤ : SimpleGraph (Fin 2))} =
        Set.Icc (1 / 2) 1 := by
    ext x
    simp only [twoVertexContainment, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p.2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, by linarith, h2⟩, h1, rfl⟩
  rw [containmentThreshold, h, csInf_Icc (by norm_num)]

-- At density `1/2` the complete outcome alone supplies the cutoff for every subgraph.
example : subgraphExpectationThreshold 2 (⊤ : SimpleGraph (Fin 2)) ≤ 1 / 2 := by
  let q : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hmem : (1 / 2 : ℝ) ∈ Subtype.val ''
      {p : I | ∀ F : (⊤ : SimpleGraph (Fin 2)).Subgraph,
        (1 / 2 : ℝ) ≤ binomialExpectedCopies 2 p F.coe} := by
    refine ⟨q, ?_, rfl⟩
    intro F
    rw [binomialExpectedCopies, integral_fintype .of_finite]
    have hterm : (binomialRandom (Fin 2) q).real {⊤} •
        ((⊤ : SimpleGraph (Fin 2)).copyCount F.coe : ℝ) ≤
        ∑ G, (binomialRandom (Fin 2) q).real {G} • (G.copyCount F.coe : ℝ) :=
      Finset.single_le_sum
        (f := fun G => (binomialRandom (Fin 2) q).real {G} • (G.copyCount F.coe : ℝ))
        (fun G _ => smul_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ _)
    have hμ : (binomialRandom (Fin 2) q).real {⊤} = 1 / 2 := by
      rw [measureReal_def, binomialRandom_singleton, twoVertexCompleteEdgeCount]
      simp [q]
    have hc : (1 : ℝ) ≤ ((⊤ : SimpleGraph (Fin 2)).copyCount F.coe : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (copyCount_pos.2 F.coe_isContained).ne'
    rw [hμ, smul_eq_mul] at hterm
    linarith
  exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact p.2.1⟩ hmem

end SimpleGraph
