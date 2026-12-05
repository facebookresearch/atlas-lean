/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.InducedWidth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for induced width -/

namespace MathlibExtTest.Combinatorics.SimpleGraph.InducedWidth

open _root_.SimpleGraph

-- The path with centre 2. Filling at 2 must connect 0 and 1.
private def twoLeafPath : SimpleGraph (Fin 3) where
  Adj x y := (x = 2 ∧ y ≠ 2) ∨ (y = 2 ∧ x ≠ 2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

example : ¬ twoLeafPath.Adj 0 1 ∧
    (inducedGraph (Equiv.refl (Fin 3)) twoLeafPath).Adj 0 1 := by
  have hr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  constructor
  · norm_num [twoLeafPath]
  · simp [inducedGraph, hr, fillEarlierNeighbours_adj, twoLeafPath]

example : inducedWidth (Equiv.refl (Fin 3)) twoLeafPath = 2 := by
  classical
  let order := Equiv.refl (Fin 3)
  let G := inducedGraph order twoLeafPath
  let earlier (v : Fin 3) := Finset.univ.filter fun u => order u < order v ∧ G.Adj v u
  change Finset.univ.sup (fun v => (earlier v).card) = 2
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    have hsub : earlier v ⊆ Finset.univ.erase v := by
      intro u hu
      have hlt := (Finset.mem_filter.mp hu).2.1
      exact Finset.mem_erase.mpr ⟨fun he => (lt_irrefl (order v)) (he ▸ hlt), Finset.mem_univ _⟩
    calc
      (earlier v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; decide
  · have hle := le_inducedGraph order twoLeafPath
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ earlier 2 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · subst u
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hle (by norm_num [twoLeafPath])⟩
      · have h' := Finset.mem_singleton.mp h
        subst u
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hle (by norm_num [twoLeafPath])⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)] at hcard
    exact hcard.trans (Finset.le_sup (f := fun v => (earlier v).card) (Finset.mem_univ _))

-- Here eliminating 3 first creates 0–2. Eliminating 2 then uses that new edge to add 0–1.
private def fourVertexPath : SimpleGraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨
    (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  symm := ⟨by intro x y h; aesop⟩
  loopless := ⟨by intro x h; fin_cases x <;> simp_all⟩

example : ¬ fourVertexPath.Adj 0 1 ∧
    (inducedGraph (Equiv.refl (Fin 4)) fourVertexPath).Adj 0 1 := by
  have hr : (List.finRange 4).reverse = [3, 2, 1, 0] := by decide
  constructor
  · norm_num [fourVertexPath]
  · simp [inducedGraph, hr, fillEarlierNeighbours_adj, fourVertexPath]

-- Ordinary width is two in this order. Filling at 4 adds 0–3, so vertex 3
-- has three earlier neighbours in the induced graph.
private def forkGraph : SimpleGraph (Fin 5) where
  Adj x y := (x = 3 ∧ (y = 1 ∨ y = 2 ∨ y = 4)) ∨ (y = 3 ∧ (x = 1 ∨ x = 2 ∨ x = 4)) ∨
    (x = 4 ∧ y = 0) ∨ (y = 4 ∧ x = 0)
  symm := ⟨by intro x y h; aesop⟩
  loopless := ⟨by intro x h; fin_cases x <;> simp_all⟩

example : 3 ≤ inducedWidth (Equiv.refl (Fin 5)) forkGraph := by
  classical
  let order := Equiv.refl (Fin 5)
  let earlier (v : Fin 5) :=
    Finset.univ.filter fun u => order u < order v ∧ (inducedGraph order forkGraph).Adj v u
  change 3 ≤ Finset.univ.sup fun v => (earlier v).card
  have hr : (List.finRange 5).reverse = [4, 3, 2, 1, 0] := by decide
  have h0 : (inducedGraph order forkGraph).Adj 3 0 := by
    simp [order, inducedGraph, hr, fillEarlierNeighbours_adj, forkGraph]
  have hle := le_inducedGraph order forkGraph
  have h1 : (inducedGraph order forkGraph).Adj 3 1 := hle (by norm_num [forkGraph])
  have h2 : (inducedGraph order forkGraph).Adj 3 2 := hle (by norm_num [forkGraph])
  have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ earlier 3 := by
    intro u hu
    have hm : u = 0 ∨ u = 1 ∨ u = 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
    rcases hm with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h2⟩
  have hcard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  rw [← hcard]
  exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := fun v => (earlier v).card)
    (Finset.mem_univ (3 : Fin 5)))

example : inducedWidth (Equiv.refl (Fin 0)) (⊥ : SimpleGraph (Fin 0)) = 0 := by
  simp [inducedWidth]

/-! ### Chains: `pathGraph n` in its natural order -/

-- The acceptance instances: a chain has induced width one.
theorem inducedWidth_pathGraph_two : inducedWidth (Equiv.refl (Fin 2)) (pathGraph 2) = 1 :=
 by
  exact inducedWidth_pathGraph (by norm_num)

theorem inducedWidth_pathGraph_seven : inducedWidth (Equiv.refl (Fin 7)) (pathGraph 7) = 1 :=
 by
  exact inducedWidth_pathGraph (by norm_num)

-- Boundaries: no vertex and one vertex.
theorem inducedWidth_pathGraph_zero : inducedWidth (Equiv.refl (Fin 0)) (pathGraph 0) = 0 :=
 by
  exact inducedWidth_pathGraph_of_le_one (by norm_num)

theorem inducedWidth_pathGraph_one : inducedWidth (Equiv.refl (Fin 1)) (pathGraph 1) = 0 :=
 by
  exact inducedWidth_pathGraph_of_le_one (by norm_num)

-- No fill edge joins two vertices of the chain that are not consecutive.
theorem not_adj_inducedGraph_pathGraph_four :
    ¬ (inducedGraph (Equiv.refl (Fin 4)) (pathGraph 4)).Adj 0 2 :=
 by
  rw [inducedGraph_pathGraph, pathGraph_adj]
  decide

-- An evaluation check that does not use `inducedWidth_pathGraph`: remove the fill pass with
-- `inducedGraph_pathGraph`, then compute the maximum.
theorem inducedWidth_pathGraph_four_eval :
    inducedWidth (Equiv.refl (Fin 4)) (pathGraph 4) = 1 :=
 by
  unfold inducedWidth
  rw [inducedGraph_pathGraph]
  simp only [Equiv.refl_apply]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro v _
    fin_cases v <;> dsimp only <;> rw [Finset.card_le_one] <;>
      intro a ha b hb <;> revert ha hb <;>
      fin_cases a <;> fin_cases b <;> intro ha hb <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        pathGraph_adj] at ha hb <;>
      revert ha hb <;> decide
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (1 : Fin 4)))
    rw [Finset.one_le_card]
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathGraph_adj]
    decide

private theorem iw_t_swap_adj (x y : Fin 3) :
    (inducedGraph (Equiv.swap (1 : Fin 3) 2) (pathGraph 3)).Adj x y ↔ x ≠ y := by
  have hfold : (List.finRange 3).reverse = [2, 1, 0] := by decide
  fin_cases x <;> fin_cases y <;> unfold inducedGraph <;>
    simp [hfold, List.foldl_cons, List.foldl_nil,
      fillEarlierNeighbours_adj, pathGraph_adj] <;>
    decide

-- The ordering matters: with the middle vertex of the three-vertex chain last, its two
-- neighbours become adjacent and the induced width is two.
theorem inducedWidth_pathGraph_three_swap :
    inducedWidth (Equiv.swap (1 : Fin 3) 2) (pathGraph 3) = 2 :=
 by
  unfold inducedWidth
  simp only [iw_t_swap_adj]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro v _
    fin_cases v
    · refine le_trans ?_ (by decide : (1 : ℕ) ≤ 2)
      rw [Finset.card_le_one]
      intro a ha b hb
      revert ha hb
      fin_cases a <;> fin_cases b <;> intro ha hb <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb <;>
        revert ha hb <;> decide
    · refine le_trans (Finset.card_le_card ?_)
        (show ({0, 2} : Finset (Fin 3)).card ≤ 2 from by decide)
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      revert hu
      fin_cases u <;> intro hu <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu <;>
        revert hu <;> decide
    · refine le_trans ?_ (by decide : (1 : ℕ) ≤ 2)
      rw [Finset.card_le_one]
      intro a ha b hb
      revert ha hb
      fin_cases a <;> fin_cases b <;> intro ha hb <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb <;>
        revert ha hb <;> decide
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (1 : Fin 3)))
    conv_lhs =>
      rw [show (2 : ℕ) = ({0, 2} : Finset (Fin 3)).card from by decide]
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with rfl | rfl <;> decide

/-! ### The tree of Dechter's Fig. 6 -/

-- Vertices A, ..., G are `0, ..., 6`: A has children B and C, B has children D and E, and C has
-- children F and G. In the order A, ..., G every vertex follows its parent.
private def figSixTree : SimpleGraph (Fin 7) where
  Adj x y := (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2)) ∨
    (x = 1 ∧ (y = 3 ∨ y = 4)) ∨ (y = 1 ∧ (x = 3 ∨ x = 4)) ∨
    (x = 2 ∧ (y = 5 ∨ y = 6)) ∨ (y = 2 ∧ (x = 5 ∨ x = 6))
  symm := ⟨by intro x y h; aesop⟩
  loopless := ⟨by intro x h; fin_cases x <;> simp_all⟩

private theorem iw_t_figSix_adj (x y : Fin 7) :
    figSixTree.Adj x y ↔
      (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2)) ∨
      (x = 1 ∧ (y = 3 ∨ y = 4)) ∨ (y = 1 ∧ (x = 3 ∨ x = 4)) ∨
      (x = 2 ∧ (y = 5 ∨ y = 6)) ∨ (y = 2 ∧ (x = 5 ∨ x = 6)) :=
  Iff.rfl

-- Every vertex has at most one earlier neighbour, its parent, so no edge is filled.
theorem inducedGraph_figSixTree : inducedGraph (Equiv.refl (Fin 7)) figSixTree = figSixTree :=
 by
  apply inducedGraph_eq_self_of_isClique_earlierNeighbours
  intro v
  fin_cases v <;> apply IsClique.of_subsingleton <;> intro x hx y hy <;>
    revert hx hy <;> fin_cases x <;> fin_cases y <;> intro hx hy <;>
    simp only [Set.mem_ofPred_eq, Equiv.refl_apply, iw_t_figSix_adj] at hx hy <;>
    revert hx hy <;> decide

theorem inducedWidth_figSixTree : inducedWidth (Equiv.refl (Fin 7)) figSixTree = 1 :=
 by
  unfold inducedWidth
  rw [inducedGraph_figSixTree]
  simp only [Equiv.refl_apply]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro v _
    fin_cases v <;> dsimp only <;> rw [Finset.card_le_one] <;>
      intro a ha b hb <;> revert ha hb <;>
      fin_cases a <;> fin_cases b <;> intro ha hb <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        iw_t_figSix_adj] at ha hb <;>
      revert ha hb <;> decide
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (1 : Fin 7)))
    rw [Finset.one_le_card]
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iw_t_figSix_adj]
    decide

#print axioms fillEarlierNeighbours_eq_self_iff
#print axioms inducedGraph_eq_self_of_isClique_earlierNeighbours
#print axioms inducedGraph_pathGraph
#print axioms inducedWidth_pathGraph
#print axioms inducedWidth_pathGraph_of_le_one

end MathlibExtTest.Combinatorics.SimpleGraph.InducedWidth
