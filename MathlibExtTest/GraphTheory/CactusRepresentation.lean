/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CactusRepresentation
import MathlibExtTest.Combinatorics.Graph.WeightedCactus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

open WeightedCactus MathlibExtTest.Combinatorics.GraphWeightedCactus
open scoped BigOperators

namespace CactusRepresentationTest

-- Two parallel edges from 0 to 1 and one edge from 1 to 2, each of weight two.
-- The global minimum is two; separating 0 from 1 costs four.
private abbrev V := Fin 3
private abbrev W := Fin 2
private abbrev G := withPendant
private abbrev H := twoParallel
private abbrev w (_ : V) : ℝ := 2
private abbrev h (_ : W) : ℝ := 1
private def q (x : V) : W := if x = 2 then 1 else 0
private def crosses {α : Type*} [DecidableEq α] (U : Finset α) (x y : α) := ¬(x ∈ U ↔ y ∈ U)
private instance {α : Type*} [DecidableEq α] (U : Finset α) (x y : α) : Decidable (crosses U x y) :=
  inferInstanceAs (Decidable (¬(x ∈ U ↔ y ∈ U)))
private def gCost (U : Finset V) :=
  (if crosses U 0 1 then 4 else 0) + if crosses U 1 2 then 2 else 0
private def hCost (U : Finset W) := if crosses U 0 1 then 2 else 0
private def separ {α : Type*} [DecidableEq α] (R S : Finset α) :=
  (R ∩ S).Nonempty ∧ (R \ S).Nonempty
private instance {α : Type*} [DecidableEq α] (R S : Finset α) : Decidable (separ R S) :=
  inferInstanceAs (Decidable (_ ∧ _))

open Classical in
private theorem weightedSum {α β : Type*} [Fintype β] (K : Graph α β) (f : β → ℝ) (U : Set α) :
    shoreWeight K f U = ∑ e : β, (if e ∈ K.edgeCut U then f e else 0) := by
  classical
  unfold shoreWeight
  have eq : (Set.toFinite (K.edgeCut U)).toFinset = Finset.univ.filter (· ∈ K.edgeCut U) := by
    ext; simp
  rw [eq, Finset.sum_filter]

private theorem crossing_link {α β : Type*} [DecidableEq α] {K : Graph α β} {e : β} {x y : α}
    (link : K.IsLink e x y) (U : Finset α) : e ∈ K.edgeCut U ↔ crosses U x y := by
  rw [link.mem_edgeCut_iff]; change (_ ∧ _) ∨ (_ ∧ _) ↔ ¬(_ ↔ _); tauto

private theorem gWeight (S : Finset V) : shoreWeight G w S = (gCost S : ℝ) := by
  classical
  have a := crossing_link (show G.IsLink 0 0 1 from Or.inl rfl) S
  have b := crossing_link (show G.IsLink 1 0 1 from Or.inl rfl) S
  have c := crossing_link (show G.IsLink 2 1 2 from Or.inl rfl) S
  rw [weightedSum, Fin.sum_univ_three]; simp only [a, b, c, gCost]
  split_ifs <;> norm_num

private theorem hWeight (S : Finset W) : shoreWeight H h S = (hCost S : ℝ) := by
  classical
  have a := crossing_link (show H.IsLink 0 0 1 from Or.inl rfl) S
  have b := crossing_link (show H.IsLink 1 0 1 from Or.inl rfl) S
  rw [weightedSum, Fin.sum_univ_two]; simp only [a, b, hCost]; split_ifs <;> norm_num

private theorem sep_fin {α β : Type*} [DecidableEq α] (K : Graph α β) (all : K.vertexSet = Set.univ)
    (R S : Finset α) : SeparatesTerminals K R S ↔ separ R S := by
  unfold SeparatesTerminals separ
  rw [all, and_iff_right (Set.subset_univ _), ← Finset.coe_inter, ← Finset.coe_sdiff]
  rfl

private theorem value_of_finite {α β : Type*} [Fintype α] [DecidableEq α] [Finite β]
    (K : Graph α β) (f : β → ℝ) (all : K.vertexSet = Set.univ) (cost : Finset α → ℕ)
    (weight : ∀ S : Finset α, shoreWeight K f S = (cost S : ℝ)) (R : Finset α) (n : ℕ)
    (check : (∃ S, separ R S ∧ cost S = n) ∧ ∀ S, separ R S → n ≤ cost S) :
    IsTerminalCutValue K f R n := by
  classical
  obtain ⟨⟨S, sep, eq⟩, low⟩ := check
  refine ⟨⟨↑S, (sep_fin K all R S).mpr sep, (weight S).trans (by exact_mod_cast eq)⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨S, rfl⟩ : ∃ S : Finset α, (S : Set α) = U := ⟨U.toFinset, Set.coe_toFinset U⟩
  rw [weight]; exact_mod_cast low S ((sep_fin K all R S).mp hU)

private theorem gValue : IsTerminalCutValue G w G.vertexSet 2 := by
  change IsTerminalCutValue G w Set.univ 2
  simpa only [Finset.coe_univ, Nat.cast_ofNat] using
    value_of_finite G w rfl gCost gWeight Finset.univ 2 (by decide)
private theorem hValue : IsTerminalCutValue H h H.vertexSet 2 := by
  change IsTerminalCutValue H h Set.univ 2
  simpa only [Finset.coe_univ, Nat.cast_ofNat] using
    value_of_finite H h rfl hCost hWeight Finset.univ 2 (by decide)

private theorem hData : IsMinCutWeightedCactus H h 2 := by
  refine ⟨twoParallel_isCactus, by norm_num, ?_, fun _ _ ↦ by norm_num, hValue⟩
  rintro e ⟨_, no⟩
  exact (no ⟨mem_edgeSet_ofEnds _ e, Set.univ, twoParallel_isCycle_univ, Set.mem_univ _⟩).elim

private def pre (S : Finset W) := Finset.univ.filter fun x : V ↦ q x ∈ S
private theorem pre_spec (U : Finset W) : G.vertexSet ∩ q ⁻¹' (U : Set W) = (pre U : Set V) := by
  ext x; simp [pre, G, withPendant, ofEnds]

private theorem shore_fin {α β : Type*} [Fintype α] [DecidableEq α] [Finite β] (K : Graph α β)
    (f : β → ℝ) (all : K.vertexSet = Set.univ) (cost : Finset α → ℕ)
    (weight : ∀ S : Finset α, shoreWeight K f S = (cost S : ℝ)) (S : Finset α) :
    (S : Set α) ∈ cutShoresAt K f K.vertexSet 2 ↔ separ Finset.univ S ∧ cost S = 2 := by
  change SeparatesTerminals K K.vertexSet S ∧ _ = _ ↔ _
  have v : K.vertexSet = (↑(Finset.univ : Finset α) : Set α) := all.trans Finset.coe_univ.symm
  rw [v, sep_fin, weight]; norm_cast; exact all

private theorem represents : IsCactusRepresentation G w H h q 2 := by
  classical
  refine ⟨gValue, hData, fun _ _ ↦ Set.mem_univ _, Set.ext ?_⟩
  intro U
  obtain ⟨S, rfl⟩ : ∃ S : Finset V, (S : Set V) = U := ⟨U.toFinset, Set.coe_toFinset U⟩
  rw [shore_fin G w rfl gCost gWeight]
  have check : ∀ S : Finset V, (∃ X : Finset W, (separ Finset.univ X ∧ hCost X = 2) ∧ pre X = S) ↔
      separ Finset.univ S ∧ gCost S = 2 := by decide
  rw [← check]; constructor
  · rintro ⟨X, hX, eq⟩
    obtain ⟨T, rfl⟩ : ∃ T : Finset W, (T : Set W) = X := ⟨X.toFinset, Set.coe_toFinset X⟩
    exact ⟨T, (shore_fin H h rfl hCost hWeight T).mp hX,
      Finset.coe_injective ((pre_spec T).symm.trans eq)⟩
  · rintro ⟨T, hT, rfl⟩; exact ⟨↑T, (shore_fin H h rfl hCost hWeight T).mpr hT, pre_spec T⟩

private abbrev Q : Set V := {0, 1}
private theorem four : IsTerminalCutValue G w Q 4 := by
  change IsTerminalCutValue G w {0, 1} 4
  simpa only [Finset.coe_insert, Finset.coe_singleton, Nat.cast_ofNat] using
    value_of_finite G w rfl gCost gWeight {0, 1} 4 (by decide)

example : ¬ IsSteinerCactus G w Q H h (fun x ↦ q x.val) 2 := by
  intro rep; exact (by norm_num : (2 : ℝ) ≠ 4) (rep.2.1.unique four)

example : IsSteinerCactus G w {0, 2} H h (fun x ↦ q x.val) 2 := by
  apply (cactusRepresentation_terminal_iff represents {0, 2} (Set.subset_univ _)).mpr
  refine ⟨({2} : Finset V), (shore_fin G w rfl gCost gWeight _).mpr (by decide), ?_⟩
  exact ⟨Set.subset_univ _, ⟨2, Or.inr rfl, by decide⟩, 0, Or.inl rfl, by decide⟩

-- The identification joining 0 and 1 is safe on G: the pairwise value is four, strictly
-- above the global value two. The two parallel labels become loops and do not affect cuts.
private theorem safe : ∀ S ∈ cutShoresAt G w G.vertexSet 2, ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet,
    q x = q y → (x ∈ S ↔ y ∈ S) := by
  intro S hS x hx y hy eq
  obtain ⟨_, _, _, repr⟩ := represents
  obtain ⟨X, _, rfl⟩ := repr.symm ▸ hS
  change (x ∈ G.vertexSet ∧ q x ∈ X) ↔ (y ∈ G.vertexSet ∧ q y ∈ X)
  simp only [hx, hy, eq, true_and]

example : IsCactusRepresentation (G.map q) w H h id 2 ∧
    (∃ μ, IsTerminalCutValue G w {0, 1} μ ∧ (2 : ℝ) < μ) := by
  have joint := (cactusRepresentation_comp_iff gValue q id).mp represents
  have quotient := (mincut_quotient_iff (R := G.vertexSet) Set.Subset.rfl gValue q).mp safe
  exact ⟨joint.1, (mincut_quotient_iff_pairwise gValue q).mp quotient 0 trivial 1 trivial
    (by decide) (by decide)⟩

-- Change the pendant weight so that both links of the underlying path have total weight two.
-- This same three-vertex cactus can represent the two-node graph even though its middle node
-- is empty. Its two different left shores both represent the same singleton of the source.
private def weight' (e : V) : ℝ := if e = 2 then 2 else 1
private def cost' (S : Finset V) :=
  (if crosses S 0 1 then 2 else 0) + if crosses S 1 2 then 2 else 0
private def embed (v : W) : V := if v = 0 then 0 else 2
private def pre' (S : Finset V) := Finset.univ.filter fun v : W ↦ embed v ∈ S

private theorem weight_formula (S : Finset V) : shoreWeight G weight' S = (cost' S : ℝ) := by
  classical
  have a := crossing_link (show G.IsLink 0 0 1 from Or.inl rfl) S
  have b := crossing_link (show G.IsLink 1 0 1 from Or.inl rfl) S
  have c := crossing_link (show G.IsLink 2 1 2 from Or.inl rfl) S
  rw [weightedSum, Fin.sum_univ_three]
  simp only [a, b, c, cost', show weight' 0 = 1 by rfl,
    show weight' 1 = 1 by rfl, show weight' 2 = 2 by rfl]
  split_ifs <;> norm_num

private theorem gValue' : IsTerminalCutValue G weight' G.vertexSet 2 := by
  change IsTerminalCutValue G weight' Set.univ 2
  simpa only [Finset.coe_univ, Nat.cast_ofNat] using
    value_of_finite G weight' rfl cost' weight_formula Finset.univ 2 (by decide)

private theorem onlyCycle {C : Set V} (hc : IsCycle G C) : C = {0, 1} := by
  have sub : C ⊆ {0, 1} := by
    intro e he
    have ne : e ≠ 2 := fun eq ↦ withPendant_isTreeEdge.2 ⟨mem_edgeSet_ofEnds _ _, C, hc, eq ▸ he⟩
    fin_cases e <;> simp_all
  apply Set.eq_of_subset_of_ncard_le sub
  rw [Set.ncard_pair (by decide)]
  obtain ⟨n, v, e, _, inj, _, rfl⟩ := hc
  rw [Set.ncard_range_of_injective inj, Nat.card_fin]; omega

private theorem data' : IsMinCutWeightedCactus G weight' 2 := by
  have both : IsCycle G {0, 1} := by
    refine ⟨0, ![0, 1], ![0, 1], by decide, by decide, ?_, ?_⟩
    · intro i; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · ext x; change (∃ i : Fin 2, (![0, 1] : Fin 2 → V) i = x) ↔ _
      fin_cases x <;> decide
  have graph : IsCactus G := by
    refine ⟨⟨0, trivial⟩, ?_, fun _ C D hC hD _ _ ↦ (onlyCycle hC).trans (onlyCycle hD).symm⟩
    intro x _ y _
    have step₁ : G.Adj 0 1 := ⟨0, Or.inl rfl⟩
    have step₂ : G.Adj 1 2 := ⟨2, Or.inl rfl⟩
    have l := Relation.ReflTransGen.single step₁
    have r := Relation.ReflTransGen.single step₂
    have l' := Relation.ReflTransGen.single step₁.symm
    have r' := Relation.ReflTransGen.single step₂.symm
    fin_cases x <;> fin_cases y <;> first
      | exact .refl
      | exact l
      | exact r
      | exact l'
      | exact r'
      | exact l.trans r
      | exact r'.trans l'
  refine ⟨graph, by norm_num, ?_, ?_, gValue'⟩
  · intro e he
    have no : e ∉ ({0, 1} : Set V) := fun hit ↦ he.2 ⟨he.1, _, both, hit⟩
    fin_cases e <;> simp_all [weight']
  · intro e he; obtain ⟨_, C, hc, mem⟩ := he
    rw [onlyCycle hc] at mem; fin_cases e <;> norm_num [weight'] at *

private theorem empty_middle : IsCactusRepresentation H h G weight' embed 2 := by
  classical
  refine ⟨hValue, data', fun _ _ ↦ Set.mem_univ _, Set.ext ?_⟩
  intro U
  obtain ⟨T, rfl⟩ : ∃ T : Finset W, (T : Set W) = U := ⟨U.toFinset, Set.coe_toFinset U⟩
  have preimage (S : Finset V) : H.vertexSet ∩ embed ⁻¹' (S : Set V) = (pre' S : Set W) := by
    ext x; simp [H, twoParallel, ofEnds, pre']
  have check : ∀ T : Finset W, (∃ S : Finset V, (separ Finset.univ S ∧ cost' S = 2) ∧ pre' S = T) ↔
      separ Finset.univ T ∧ hCost T = 2 := by decide
  rw [shore_fin H h rfl hCost hWeight, ← check]; constructor
  · rintro ⟨S, hS, eq⟩
    obtain ⟨X, rfl⟩ : ∃ X : Finset V, (X : Set V) = S := ⟨S.toFinset, Set.coe_toFinset S⟩
    exact ⟨X, (shore_fin G weight' rfl cost' weight_formula X).mp hS,
      Finset.coe_injective ((preimage X).symm.trans eq)⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨↑S, (shore_fin G weight' rfl cost' weight_formula S).mpr hS, preimage S⟩

example : IsCactusRepresentation H h G weight' embed 2 ∧ (1 : V) ∉ Set.range embed ∧
    ¬ Set.InjOn (fun S : Set V ↦ H.vertexSet ∩ embed ⁻¹' S)
      (cutShoresAt G weight' G.vertexSet 2) := by
  refine ⟨empty_middle, ?_, ?_⟩
  · rintro ⟨x, hx⟩; fin_cases x <;> simp [embed] at hx
  · intro inj
    let A : Finset V := {0}; let B : Finset V := {0, 1}
    have hA := (shore_fin G weight' rfl cost' weight_formula A).mpr (by decide)
    have hB := (shore_fin G weight' rfl cost' weight_formula B).mpr (by decide)
    have eq : H.vertexSet ∩ embed ⁻¹' (A : Set V) = H.vertexSet ∩ embed ⁻¹' (B : Set V) := by
      ext x; fin_cases x <;> simp [embed, A, B, H, twoParallel, ofEnds]
    have bad := Finset.coe_injective (inj hA hB eq)
    exact (by decide : A ≠ B) bad

-- Identifying 0 and 1 in the reweighted graph preserves the numerical minimum (two), but
-- destroys the minimum shore {0}. Numerical equality alone does not preserve the family.
example : IsTerminalCutValue (G.map q) weight' (G.map q).vertexSet 2 ∧
    ¬ Set.BijOn (fun X ↦ G.vertexSet ∩ q ⁻¹' X)
      (cutShoresAt (G.map q) weight' (G.map q).vertexSet 2)
      (cutShoresAt G weight' G.vertexSet 2) := by
  let K := G.map q
  have full : K.vertexSet = Set.univ := by
    apply Set.eq_univ_of_forall; intro x; fin_cases x
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨2, trivial, rfl⟩
  have preimage (U : Finset W) : G.vertexSet ∩ q ⁻¹' (U : Set W) = (pre U : Set V) := pre_spec U
  have cost (U : Finset W) : shoreWeight K weight' U = (cost' (pre U) : ℝ) := by
    have eq := (identified_cut_weight G weight' q (U : Set W)).2
    rw [preimage] at eq; exact eq.trans (weight_formula _)
  have value : IsTerminalCutValue K weight' K.vertexSet 2 := by
    rw [full]; simpa only [Finset.coe_univ, Nat.cast_ofNat] using
      value_of_finite K weight' full (fun U ↦ cost' (pre U)) cost Finset.univ 2 (by decide)
  refine ⟨value, fun bij ↦ ?_⟩
  have stable := (mincut_quotient_iff (R := G.vertexSet) Set.Subset.rfl gValue' q).mpr ⟨value, bij⟩
  let A : Finset V := {0}
  have bad := stable A ((shore_fin G weight' rfl cost' weight_formula A).mpr (by decide))
    0 trivial 1 trivial (by decide)
  exact (by decide : (1 : V) ∉ A) (bad.mp (by decide))

-- Restriction from three terminals to two must discard cactus cuts trivial on the retained
-- labels; for the parallel-edge pair there is no nontrivial projected split at the old value.
example : let R := G.vertexSet
    let φ := fun x : R ↦ q x.val
    IsSteinerCactus G w R H h φ 2 ∧
      ¬ ∃ X ∈ cutShoresAt H h H.vertexSet 2,
        ((fun x : Q ↦ q x.val) ⁻¹' X).Nonempty ∧ ((fun x : Q ↦ q x.val) ⁻¹' X)ᶜ.Nonempty := by
  intro R φ
  have rep : IsSteinerCactus G w R H h φ 2 := by
    apply (cactusRepresentation_terminal_iff represents R Set.Subset.rfl).mpr
    obtain ⟨S,sep,eq⟩ := gValue.1; exact ⟨S,⟨sep,eq⟩,sep⟩
  refine ⟨rep, ?_⟩
  have test := (steinerCactus_restrict_iff (Q := Q) (R := R) (Set.subset_univ _) rep).2.1
  intro split
  exact (by norm_num : (2 : ℝ) ≠ 4) ((test.mpr split).unique four)

end CactusRepresentationTest
