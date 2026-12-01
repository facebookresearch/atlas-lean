/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the planted clique model

On three vertices, fixing edge `01` leaves four equiprobable outputs, each with two of the
original eight graphs as preimages. On two vertices, planting the full set replaces a fair
coin by the complete graph. A singleton prior pins the exact search target without adding any
edges.
-/

open SimpleGraph
open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

private def plantedPair : Finset (Fin 3) := {0, 1}

private def outside (b c : Bool) : SimpleGraph (Fin 3) :=
  (if b then edge 0 2 else ⊥) ⊔ (if c then edge 1 2 else ⊥)

private lemma outside_not_adj_01 (b c : Bool) : ¬ (outside b c).Adj 0 1 := by
  cases b <;> cases c <;> simp [outside, sup_adj, edge_adj]

private lemma config_fiber (b c : Bool) :
    {G : SimpleGraph (Fin 3) | ∀ i j, (outside b c ⊔ edge 0 1).Adj i j ↔
        G.Adj i j ∨ (i ∈ plantedPair ∧ j ∈ plantedPair ∧ i ≠ j)} =
      {outside b c, outside b c ⊔ edge 0 1} := by
  have hc (i j : Fin 3) : (edge 0 1 : SimpleGraph (Fin 3)).Adj i j ↔
      i ∈ plantedPair ∧ j ∈ plantedPair ∧ i ≠ j := by
    fin_cases i <;> fin_cases j <;> simp [edge_adj, plantedPair]
  ext G
  simp only [Set.mem_ofPred_eq, ← hc, ← sup_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hAdj
    simp only [sup_adj] at hAdj
    by_cases he : G.Adj 0 1
    · right
      ext i j
      rw [sup_adj, hAdj i j]
      exact (or_iff_left_of_imp fun ha => ((edge_le_iff (G := G)).2 (Or.inr he)) ha).symm
    · left
      have hNot (i j : Fin 3) (hEdge : (edge 0 1 : SimpleGraph (Fin 3)).Adj i j) :
          ¬ G.Adj i j ∧ ¬ (outside b c).Adj i j := by
        rw [edge_adj] at hEdge
        rcases hEdge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he, outside_not_adj_01 b c⟩
        · rw [G.adj_comm 1 0, (outside b c).adj_comm 1 0]
          exact ⟨he, outside_not_adj_01 b c⟩
      ext i j
      by_cases hij : (edge 0 1 : SimpleGraph (Fin 3)).Adj i j
      · simp [(hNot i j hij).1, (hNot i j hij).2]
      · simpa [hij] using (hAdj i j).symm
  · rintro (rfl | rfl) <;> simp

-- Each outcome has probability 2/8, not 1/8 (two preimages) or 1/2 (two independent coins).
example (b c : Bool) :
    (plantedCliqueModel 3).conditionalLaw plantedPair (outside b c ⊔ edge 0 1)
      = 1 / 4 := by
  have hn : outside b c ≠ outside b c ⊔ edge 0 1 := by
    intro h
    have hadj : (outside b c ⊔ edge 0 1).Adj 0 1 := (sup_adj ..).2 (.inr (by simp [edge_adj]))
    exact outside_not_adj_01 b c (h ▸ hadj)
  let fiber : Finset (SimpleGraph (Fin 3)) := {outside b c, outside b c ⊔ edge 0 1}
  have hFiber : (fiber : Set (SimpleGraph (Fin 3))) = {outside b c, outside b c ⊔ edge 0 1} := by
    simp [fiber]
  have hNotMem : outside b c ∉ ({outside b c ⊔ edge 0 1} : Finset (SimpleGraph (Fin 3))) :=
    Finset.mem_singleton.not.mpr hn
  rw [plantedCliqueModel_conditionalLaw_apply, config_fiber, ← hFiber,
    PMF.toOuterMeasure_apply_finset]
  simp only [fiber, Finset.sum_insert hNotMem, Finset.sum_singleton,
    plantedCliqueModel_nullLaw_apply, show (3 : ℕ).choose 2 = 3 by decide]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have hquarter : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 / 4 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  rw [← hhalf, ← hquarter]
  simp only [← ENNReal.coe_pow, ← ENNReal.coe_add, ENNReal.coe_inj]
  apply Subtype.ext
  norm_num

-- No edges are forced when the planted set is empty.
example : (plantedCliqueModel 2).conditionalLaw ∅ ⊥ = 1 / 2 := by
  rw [plantedCliqueModel_conditionalLaw_apply]
  have h : {G : SimpleGraph (Fin 2) | ∀ i j, (⊥ : SimpleGraph (Fin 2)).Adj i j ↔
      G.Adj i j ∨ (i ∈ (∅ : Finset (Fin 2)) ∧ j ∈ (∅ : Finset (Fin 2)) ∧ i ≠ j)} = {⊥} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, false_and, or_false, Set.mem_singleton_iff]
    exact ⟨fun hg => by ext i j; exact (hg i j).symm, fun hg => by subst G; simp⟩
  rw [h, PMF.toOuterMeasure_apply_singleton, plantedCliqueModel_nullLaw_apply,
    show (2 : ℕ).choose 2 = 1 by decide, pow_one]

-- At order zero both graph laws concentrate on the only graph.
example : (plantedCliqueModel 0).nullLaw ⊥ = 1 := by
  simp [plantedCliqueModel_nullLaw_apply]

example : (plantedCliqueModel 0).conditionalLaw ∅ ⊥ = 1 := by
  rw [plantedCliqueModel_conditionalLaw_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro G _ i
  exact Fin.elim0 i

private lemma full_mass (G : SimpleGraph (Fin 2)) :
    (plantedCliqueModel 2).conditionalLaw Finset.univ G =
      if G = ⊤ then 1 else 0 := by
  rw [plantedCliqueModel_conditionalLaw_apply]
  have h (H : SimpleGraph (Fin 2)) (i j : Fin 2) :
      H.Adj i j ∨ (i ∈ (Finset.univ : Finset (Fin 2)) ∧ j ∈ (Finset.univ : Finset (Fin 2)) ∧
        i ≠ j) ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j := by
    simp only [Finset.mem_univ, true_and, top_adj]
    exact or_iff_right_of_imp Adj.ne
  have he : (∀ i j, G.Adj i j ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j) ↔ G = ⊤ :=
    ⟨fun hg => by ext i j; exact hg i j, fun hg => by subst G; simp⟩
  simp_rw [h, he]
  by_cases hG : G = ⊤
  · simp only [hG, Set.ofPred_true, ite_true]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  · simp [hG]

example : (plantedCliqueModel 2).conditionalLaw Finset.univ ⊤ = 1 := by
  simpa using full_mass ⊤

example : (plantedCliqueModel 2).conditionalLaw Finset.univ ⊥ = 0 := by
  have h : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := by
    intro h
    have ha : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
    simp [← h] at ha
  simpa [h] using full_mass ⊥

-- Edges 01 and 02 but not 12: both signs outside the mask are nonzero.
private def mixed : SimpleGraph (Fin 3) := edge 0 1 ⊔ edge 0 2

example : mixed.signedAdjMatrix 0 1 = 1 := by
  simp [signedAdjMatrix_apply, mixed, sup_adj, edge_adj]

example : mixed.signedAdjMatrix 2 2 = 0 := by
  simp [signedAdjMatrix_apply]

example : mixed.plantedCliqueNoiseMatrix plantedPair 0 1 = 0 := by
  simp [plantedCliqueNoiseMatrix_apply, plantedPair]

example : mixed.plantedCliqueNoiseMatrix plantedPair 0 2 = 1 := by
  simp [plantedCliqueNoiseMatrix_apply, plantedPair, mixed, sup_adj, edge_adj]

example : mixed.plantedCliqueNoiseMatrix plantedPair 2 0 = 1 := by
  simp [plantedCliqueNoiseMatrix_apply, plantedPair, mixed, sup_adj, edge_adj]

example : mixed.plantedCliqueNoiseMatrix plantedPair 1 2 = -1 := by
  simp [plantedCliqueNoiseMatrix_apply, plantedPair, mixed, sup_adj, edge_adj]

example : mixed.plantedCliqueNoiseMatrix plantedPair 2 2 = 0 := by
  simp [plantedCliqueNoiseMatrix_apply, plantedPair]

-- With the full set on two vertices, W is zero and the norm bound is sharp: M - vvᵀ is -I.
example :
    let v : Fin 2 → ℝ := fun _ => 1
    ‖(⊤ : SimpleGraph (Fin 2)).signedAdjMatrix - Matrix.vecMulVec v v‖ = 1 := by
  dsimp only
  have h : (⊤ : SimpleGraph (Fin 2)).signedAdjMatrix -
      Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)) =
        -Matrix.diagonal (fun _ => 1) := by
    ext i j
    rw [Matrix.sub_apply, signedAdjMatrix_apply, Matrix.vecMulVec_apply,
      Matrix.neg_apply]
    by_cases hij : i = j <;> simp [hij, top_adj]
  rw [h, norm_neg, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · change 1 ≤ ‖(1 : Fin 2 → ℝ)‖
    simp

example : (⊤ : SimpleGraph (Fin 2)).plantedCliqueNoiseMatrix Finset.univ = 0 := by
  ext i j
  simp [plantedCliqueNoiseMatrix_apply]

-- Client example: the conditional support gives the hypothesis of the matrix decomposition.
example {G : SimpleGraph (Fin 3)}
    (h : G ∈ ((plantedCliqueModel 3).conditionalLaw plantedPair).support) :
    let v := (plantedPair : Set (Fin 3)).indicator fun _ => (1 : ℝ)
    G.signedAdjMatrix =
      Matrix.vecMulVec v v - Matrix.diagonal v +
        G.plantedCliqueNoiseMatrix plantedPair :=
  (plantedCliqueModel 3).signedAdj_decomposition plantedPair G
    (isNClique_of_mem_plantedCliqueModel_support h)

-- The exported bound keeps the additive constant one.
example {G : SimpleGraph (Fin 3)}
    (h : G ∈ ((plantedCliqueModel 3).conditionalLaw plantedPair).support) :
    let v := (plantedPair : Set (Fin 3)).indicator fun _ => (1 : ℝ)
    ‖G.signedAdjMatrix - Matrix.vecMulVec v v‖ ≤ ‖G.plantedCliqueNoiseMatrix plantedPair‖ + 1 :=
  (plantedCliqueModel 3).norm_signedAdj_sub_le plantedPair G
    (isNClique_of_mem_plantedCliqueModel_support h)

private def fixedTarget : {S : Finset (Fin 2) // S.card = 1} := ⟨{0}, by simp⟩

-- Against any prior (not just a point mass), always guessing {0} wins exactly its prior mass.
example (prior : PMF {S : Finset (Fin 2) // S.card = 1}) :
    (plantedCliqueModel 2).searchSuccess prior (fun _ => PMF.pure {0}) =
      prior fixedTarget := by
  rw [PlantedCliqueData.searchSuccess_eq, tsum_eq_single fixedTarget]
  · simp [fixedTarget, PMF.bind_const]
  · intro S hS
    have h : S.1 ≠ ({0} : Finset (Fin 2)) := fun h => hS (Subtype.ext h)
    simp [PMF.bind_const, PMF.pure_apply, h]

private lemma search_constant (T : Finset (Fin 2)) :
    (plantedCliqueModel 2).searchSuccess (PMF.pure fixedTarget) (fun _ => PMF.pure T) =
      if fixedTarget.1 = T then 1 else 0 := by
  rw [PlantedCliqueData.searchSuccess_eq, tsum_eq_single fixedTarget]
  · simp [PMF.bind_const, PMF.pure_apply]
  · intro S hS
    simp [PMF.pure_apply, hS]

example : (plantedCliqueModel 2).searchSuccess (PMF.pure fixedTarget)
    (fun _ => PMF.pure {0}) = 1 := by
  simpa [fixedTarget] using search_constant {0}

-- A different singleton is also a clique, but does not count as a successful recovery.
example : (plantedCliqueModel 2).searchSuccess (PMF.pure fixedTarget)
    (fun _ => PMF.pure {1}) = 0 := by
  have h : fixedTarget.1 ≠ {1} := by decide
  simpa [h] using search_constant {1}

private def full : {S : Finset (Fin 2) // S.card = 2} := ⟨Finset.univ, by decide⟩

-- The complete-graph test accepts the alternative surely but has a false positive half the time.
-- In particular the two error coordinates cannot be interchanged.
example : (plantedCliqueModel 2).detectionErrors (PMF.pure full)
    (fun G => PMF.pure (decide (G = ⊤))) = (1 / 2, 0) := by
  rw [PlantedCliqueData.detectionErrors_eq]
  have hAlt (G : SimpleGraph (Fin 2)) :
      (plantedCliqueModel 2).alternativeLaw (PMF.pure full) G =
        if G = ⊤ then 1 else 0 := by
    rw [PlantedCliqueData.alternativeLaw_apply, tsum_eq_single full]
    · simpa [full] using full_mass G
    · intro S hS
      simp [PMF.pure_apply, hS]
  congr 1
  · rw [tsum_eq_single ⊤]
    · simp [PMF.pure_apply, plantedCliqueModel_nullLaw_apply]
    · intro G hG
      simp [hG, PMF.pure_apply]
  · simp only [tsum_eq_zero_iff]
    intro G
    by_cases hG : G = ⊤ <;> simp [hAlt, hG, PMF.pure_apply]

-- A test that never reports "planted" misses every alternative graph.
example : (plantedCliqueModel 2).detectionErrors (PMF.pure full)
    (fun _ => PMF.pure false) = (0, 1) := by
  rw [PlantedCliqueData.detectionErrors_eq]
  simp only [PMF.pure_apply, Bool.true_eq_false, ite_false, ite_true, mul_zero, mul_one,
    tsum_zero, PMF.tsum_coe]

private noncomputable def weightedCoin (p q : ℝ≥0) (h : p + q = 1) : PMF Bool :=
  PMF.ofFintype (fun b => ((if b then p else q : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.coe_add, h, ENNReal.coe_one])

private noncomputable def fair : PMF Bool := weightedCoin (1 / 2) (1 / 2) (by
  apply Subtype.ext
  norm_num)

private noncomputable def biased (b : Bool) : PMF Bool :=
  if b then weightedCoin (3 / 4) (1 / 4) (by apply Subtype.ext; norm_num)
  else weightedCoin (1 / 4) (3 / 4) (by apply Subtype.ext; norm_num)

private lemma fair_apply (b : Bool) : fair b = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  cases b <;> simp [fair, weightedCoin, PMF.ofFintype_apply]

private lemma biased_apply (b a : Bool) : biased b a =
    ((if b = a then 3 / 4 else 1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  cases b <;> cases a <;> simp [biased, weightedCoin, PMF.ofFintype_apply]

private def hiddenPair (b : Bool) : {S : Finset (Fin 3) // S.card = 2} :=
  if b then ⟨plantedPair, by decide⟩ else ⟨{0, 2}, by decide⟩

private noncomputable def twoPairPrior := fair.map hiddenPair

private noncomputable def observedEdge (G : SimpleGraph (Fin 3)) : Bool := decide (G.Adj 0 1)

private noncomputable def randomizedTest (G : SimpleGraph (Fin 3)) : PMF Bool :=
  biased (observedEdge G)

private noncomputable def randomizedSearch (G : SimpleGraph (Fin 3)) : PMF (Finset (Fin 3)) :=
  (randomizedTest G).map fun b => (hiddenPair b).1

-- Complementation pairs null graphs with edge 01 with null graphs without it, at equal mass.
private lemma null_observedEdge : (plantedCliqueModel 3).nullLaw.map observedEdge =
    fair := by
  let q := (plantedCliqueModel 3).nullLaw.map observedEdge
  let flip : Equiv.Perm (SimpleGraph (Fin 3)) :=
    ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have hflip (G : SimpleGraph (Fin 3)) : observedEdge (flip G) = !observedEdge G := by
    by_cases h : G.Adj 0 1 <;> simp [observedEdge, flip, compl_adj, h]
  have he : q false = q true := by
    simp only [q, PMF.map_apply, plantedCliqueModel_nullLaw_apply]
    rw [← flip.tsum_eq (fun G => if true = observedEdge G then
      (1 / 2 : ℝ≥0∞) ^ (3 : ℕ).choose 2 else 0)]
    exact tsum_congr fun G => by rw [hflip]; cases observedEdge G <;> rfl
  have hsum : q true + q false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using q.tsum_coe
  have hhalf : q true = (1 / 2 : ℝ≥0∞) :=
    (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 (by rwa [he, ← two_mul] at hsum)
  apply PMF.ext
  intro b
  rw [fair_apply, ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  cases b
  · exact he.trans hhalf
  · exact hhalf

-- Planting 01 sets the observed bit to true. Planting 02 leaves that bit unchanged.
private lemma planted_observedEdge (b : Bool) :
    ((plantedCliqueModel 3).conditionalLaw (hiddenPair b).1).map observedEdge =
      if b then PMF.pure true else fair := by
  let addEdge (G : SimpleGraph (Fin 3)) := G ⊔ edge 0 (if b then 1 else 2)
  have he (i j : Fin 3) : (edge 0 (if b then 1 else 2) : SimpleGraph (Fin 3)).Adj i j ↔
      i ∈ (hiddenPair b).1 ∧ j ∈ (hiddenPair b).1 ∧ i ≠ j := by
    cases b <;> fin_cases i <;> fin_cases j <;> simp [edge_adj, hiddenPair, plantedPair]
  have hLaw : (plantedCliqueModel 3).conditionalLaw (hiddenPair b).1 =
      (plantedCliqueModel 3).nullLaw.map addEdge := by
    apply PMF.ext
    intro H
    rw [plantedCliqueModel_conditionalLaw_apply, ← PMF.toOuterMeasure_apply_singleton _ H,
      PMF.toOuterMeasure_map_apply]
    congr 1
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← he, ← sup_adj]
    exact ⟨fun h => by ext i j; exact (h i j).symm, fun h => by simp [addEdge, h]⟩
  rw [hLaw, PMF.map_comp]
  cases b
  · have h : observedEdge ∘ addEdge = observedEdge := by
      funext G
      simp [Function.comp_apply, addEdge, observedEdge, sup_adj, edge_adj]
    rw [h]
    exact null_observedEdge
  · have h : observedEdge ∘ addEdge = Function.const (SimpleGraph (Fin 3)) true := by
      funext G
      simp [Function.comp_apply, Function.const, addEdge, observedEdge, sup_adj, edge_adj]
    rw [h, PMF.map_const]
    rfl

private lemma fair_bind_biased : fair.bind biased = fair := by
  apply PMF.ext
  intro b
  cases b <;>
    simp only [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, fair_apply, biased_apply,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ENNReal.coe_inj] <;>
    (apply Subtype.ext; norm_num)

private lemma trial (b : Bool) :
    ((plantedCliqueModel 3).conditionalLaw (hiddenPair b).1).bind randomizedTest =
      if b then biased true else fair := by
  change (((plantedCliqueModel 3).conditionalLaw (hiddenPair b).1).bind
    (biased ∘ observedEdge)) = _
  rw [← PMF.bind_map _ observedEdge biased, planted_observedEdge]
  cases b <;> simp [fair_bind_biased, PMF.pure_bind]

private lemma search_mass (p : PMF (SimpleGraph (Fin 3))) (b : Bool) :
    (p.bind randomizedSearch) (hiddenPair b).1 = (p.bind randomizedTest) b := by
  have hInj : Function.Injective (fun b : Bool => (hiddenPair b).1) := by
    intro a b
    cases a <;> cases b <;> decide
  simp only [PMF.bind_apply, randomizedSearch]
  refine tsum_congr fun G => congrArg (p G * ·) ?_
  rw [PMF.map_apply, tsum_eq_single b]
  · simp
  · intro a ha
    exact ite_eq_right (fun h => ha (hInj h.symm))

private lemma average_two_pairs (f : {S : Finset (Fin 3) // S.card = 2} → ℝ≥0∞) :
    ∑' S, twoPairPrior S * f S = fair false * f (hiddenPair false) +
      fair true * f (hiddenPair true) := by
  simp only [twoPairPrior, PMF.map_apply, tsum_fintype, Fintype.sum_bool, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_comm]

-- Hidden 01 is recovered with chance 3/4. Hidden 02 is recovered with chance 1/2.
example : (plantedCliqueModel 3).searchSuccess twoPairPrior randomizedSearch =
    ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
  rw [PlantedCliqueData.searchSuccess_eq, average_two_pairs, search_mass, search_mass, trial,
    trial]
  simp only [fair_apply, biased_apply, Bool.false_eq_true, ite_false, ite_true, ← ENNReal.coe_mul,
    ← ENNReal.coe_add, ENNReal.coe_inj]
  apply Subtype.ext
  norm_num

-- A fair observed bit gives false positives at rate 1/2. Under the alternative, the two
-- plants miss with probabilities 1/4 and 1/2, so the false-negative rate is 3/8.
example : (plantedCliqueModel 3).detectionErrors twoPairPrior randomizedTest =
    (((1 / 2 : ℝ≥0) : ℝ≥0∞), ((3 / 8 : ℝ≥0) : ℝ≥0∞)) := by
  rw [PlantedCliqueData.detectionErrors_eq, ← PMF.bind_apply, ← PMF.bind_apply]
  have hAlt : (plantedCliqueModel 3).alternativeLaw twoPairPrior =
      twoPairPrior.bind ((plantedCliqueModel 3).conditionalLaw ∘ Subtype.val) := by
    apply PMF.ext
    intro H
    rw [PlantedCliqueData.alternativeLaw_apply, PMF.bind_apply]
    rfl
  congr 1
  · change (((plantedCliqueModel 3).nullLaw.bind (biased ∘ observedEdge)) true) = _
    rw [← PMF.bind_map _ observedEdge biased, null_observedEdge, fair_bind_biased, fair_apply]
  · rw [hAlt, PMF.bind_bind, PMF.bind_apply, average_two_pairs]
    simp only [Function.comp_apply, trial, fair_apply, biased_apply, Bool.true_eq_false,
      Bool.false_eq_true, ite_false, ite_true, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    apply Subtype.ext
    norm_num
