/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueSeedNeighborhood
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Model-level boundary and two-seed tests for planted common neighborhoods. -/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
open SimpleGraph

-- With an empty seed the entire graph survives, including when the planted set is nonempty.
example : ((plantedCliqueModel 3).conditionalLaw {1}).toMeasure
    {G | plantedCliqueModel_seedNeighborhood ∅ G = (Finset.univ : Finset (Fin 3))} = 1 := by
  have h : {G | plantedCliqueModel_seedNeighborhood ∅ G = (Finset.univ : Finset (Fin 3))} =
      (Set.univ : Set (SimpleGraph (Fin 3))) := by
    refine Set.eq_univ_of_forall fun G ↦ ?_
    change plantedCliqueModel_seedNeighborhood ∅ G = Finset.univ
    ext v
    simp
  rw [h, measure_univ]

private def seed : Finset (Fin 4) := {0, 1}
private def outside : Finset (Fin 4) := {2, 3}
private noncomputable abbrev μ := ((plantedCliqueModel 4).conditionalLaw seed).toMeasure
private noncomputable abbrev N := plantedCliqueModel_seedNeighborhood seed

private lemma survival_two (v : Fin 4) (hv : v ∉ seed) : μ {G | v ∈ N G} = 1 / 4 := by
  rw [plantedCliqueModel_seedNeighborhood_survival (S := seed) (T := seed) (by rfl) v hv]
  norm_num [show seed.card = 2 by decide]
  rw [← ENNReal.inv_pow]
  norm_num

-- Two distinct fair edges are needed for vertex 2 to survive.
example : μ {G | (2 : Fin 4) ∈ N G} = 1 / 4 := survival_two 2 (by decide)

private lemma both_survive : μ {G | N G = outside} = 1 / 16 := by
  let a : ↥(seedᶜ : Finset (Fin 4)) := ⟨2, by decide⟩
  let b : ↥(seedᶜ : Finset (Fin 4)) := ⟨3, by decide⟩
  have hab : a ≠ b := by decide
  let X := plantedCliqueModel_seedNeighborhoodIndicator seed
  have hind := (plantedCliqueModel_seedNeighborhood_iIndepFun (S := seed) (T := seed) (by rfl))
    |>.indepFun hab
  have hpre v : X v ⁻¹' ({1} : Set ℝ) = {G | v ∈ N G} := by
    ext G
    let E : Set (SimpleGraph (Fin 4)) := {H | v ∈ N H}
    change E.indicator (fun _ ↦ (1 : ℝ)) G = 1 ↔ G ∈ E
    by_cases h : G ∈ E
    · rw [Set.indicator_of_mem h]
      simp [h]
    · rw [Set.indicator_of_notMem h]
      simp [h]
  have hN : {G | N G = outside} = {G | (2 : Fin 4) ∈ N G} ∩ {G | (3 : Fin 4) ∈ N G} := by
    ext G
    change N G = outside ↔ (2 : Fin 4) ∈ N G ∧ (3 : Fin 4) ∈ N G
    constructor
    · intro h
      rw [h]
      decide
    · rintro ⟨h2, h3⟩
      ext v
      fin_cases v
      · have hv : (0 : Fin 4) ∉ N G := fun hv ↦
          (plantedCliqueModel_seedNeighborhood_mem.mp hv).1 (by decide)
        simpa [show (0 : Fin 4) ∉ outside by decide] using hv
      · have hv : (1 : Fin 4) ∉ N G := fun hv ↦
          (plantedCliqueModel_seedNeighborhood_mem.mp hv).1 (by decide)
        simpa [show (1 : Fin 4) ∉ outside by decide] using hv
      · simpa [show (2 : Fin 4) ∈ outside by decide] using h2
      · simpa [show (3 : Fin 4) ∈ outside by decide] using h3
  rw [hN, ← hpre 2, ← hpre 3]
  have hmul := hind.measure_inter_preimage_eq_mul {1} {1} (measurableSet_singleton (1 : ℝ))
    (measurableSet_singleton (1 : ℝ))
  change μ (X 2 ⁻¹' {1} ∩ X 3 ⁻¹' {1}) = μ (X 2 ⁻¹' {1}) * μ (X 3 ⁻¹' {1}) at hmul
  rw [hmul, hpre 2, hpre 3, survival_two 2 (by decide), survival_two 3 (by decide)]
  simp only [one_div]
  rw [← ENNReal.mul_inv (a := 4) (b := 4) (by norm_num) (by norm_num)]
  norm_num

-- The unique edge on the two surviving outside vertices is an independent fair edge.
-- In particular the joint probability is 1/32, not the probability 1/16 of survival.
example : μ {G | N G = outside ∧ G.induce (outside : Set (Fin 4)) = ⊤} = 1 / 32 := by
  classical
  let W := ↥(outside : Set (Fin 4))
  let A : Set W := {u | (u : Fin 4) ∈ seed}
  have hA : A = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
    exact Finset.disjoint_left.mp (show Disjoint outside seed by decide) u.2 hu
  have hForce : (fun H : SimpleGraph W ↦ H ⊔ (⊤ : SimpleGraph A).spanningCoe) = id := by
    funext H
    rw [hA]
    ext x y
    simp [sup_adj, spanningCoe, map_adj']
  have hcard : Nat.card W = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe outside |>.trans (by decide)
  have hedges : (⊤ : SimpleGraph W).edgeSet.ncard = 1 := by
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
      ← Nat.card_eq_fintype_card, hcard]
    decide
  let fair : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : (toNNReal fair : ℝ≥0∞) = 1 / 2 := by
    rw [show toNNReal fair = (1 / 2 : NNReal) by ext; norm_num [fair],
      ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have hfactor := plantedCliqueModel_seedNeighborhood_induce_factor (S := seed) (T := seed)
    (U := outside) (by rfl) (by decide) ({⊤} : Set (SimpleGraph W))
  change μ {G | N G = outside ∧ G.induce (outside : Set (Fin 4)) = ⊤} =
    μ {G | N G = outside} * ((binomialRandom W fair).map
      (fun H ↦ H ⊔ (⊤ : SimpleGraph A).spanningCoe)) {⊤} at hfactor
  rw [hfactor, both_survive, hForce, Measure.map_id, binomialRandom_singleton, hedges, hcard]
  norm_num [hhalf]
  rw [← ENNReal.mul_inv (a := 16) (b := 2) (by norm_num) (by norm_num)]
  norm_num
