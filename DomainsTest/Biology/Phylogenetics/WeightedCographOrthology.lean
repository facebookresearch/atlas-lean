/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WeightedCographOrthology
import Mathlib.Tactic.FinCases

/-! # Tests for weighted orthology editing -/

open OrthologyEditing

-- The two-vertex graph has one unordered edge, not two ordered pairs. Both edit directions cost 7.
example : editCost (⊥ : SimpleGraph (Fin 2)) ⊤ (fun _ => 7) Finset.univ = 7 := by
  classical
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h]
  simp [editCost, Finset.sym2_insert, symmDiff, sdiff_eq]
  rw [Finset.sum_insert (by decide)]
  simp

example : editCost (⊤ : SimpleGraph (Fin 2)) ⊥ (fun _ => 7) Finset.univ = 7 := by
  classical
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h]
  simp [editCost, Finset.sym2_insert, symmDiff, sdiff_eq]
  rw [Finset.sum_insert (by decide)]
  simp

-- A one-species block of three genes lies outside the two-gene stopping case.
example : minWES (fun _ : Fin 3 => ()) ⊥ (fun _ => ⊤) Finset.univ = 0 := by
  apply minWES_eq_zero_of_one_species
  · simp
  · simp

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

-- A concrete species tree with just one leaf; it has no speciation split at the root.
private def oneLeaf : RootedBinTree (Fin 1) where
  parent := fun _ => none
  root := 0
  parent_root := rfl
  parent_isSome := fun v h => (h (Subsingleton.elim v 0)).elim
  reach_root := fun v => ⟨0, congrArg some (Subsingleton.elim v 0)⟩
  binary := by simp

private theorem leafOnly (x : Fin 1) : oneLeaf.IsLeaf x := by
  classical
  simp [RootedBinTree.IsLeaf, RootedBinTree.children, oneLeaf]

-- A rooted binary gene tree with one internal root and three leaves below its two branches.
private def threeLeaves : RootedBinTree (Fin 5) where
  parent := fun i => if i = 0 then none else if i.val < 3 then some 0 else some 1
  root := 0
  parent_root := rfl
  parent_isSome := by decide
  reach_root := by
    intro v
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  binary := by
    have h : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    intro u
    rw [h]
    fin_cases u <;> simp +decide [Finset.filter_insert]

open Classical in
example : minWEC oneLeaf (fun _ : {v // threeLeaves.IsLeaf v} => ⟨0, leafOnly 0⟩)
    ⊥ (fun _ => ⊤) = 0 := by
  apply minWEC_eq_zero_of_one_species oneLeaf _ threeLeaves (Equiv.refl _)
  simp

-- A two-leaf tree: root 0 has children 1 and 2. Use this same tree for genes and species.
private def cherry : RootedBinTree (Fin 3) where
  parent := fun i => if i = 0 then none else some 0
  root := 0
  parent_root := rfl
  parent_isSome := by decide
  reach_root := by
    intro v
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  binary := by
    have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    intro u
    rw [h]
    fin_cases u <;> simp +decide [Finset.filter_insert]

private theorem cherry_children (u : Fin 3) :
    cherry.children u = if u = 0 then {1, 2} else ∅ := by
  ext i
  fin_cases i <;> fin_cases u <;> simp +decide [RootedBinTree.children, cherry]

private theorem cherry_leaf (u : Fin 3) : cherry.IsLeaf u ↔ u ≠ 0 := by
  rw [RootedBinTree.IsLeaf, cherry_children]
  split <;> simp_all

private theorem cherry_le (x y : Fin 3) : cherry.Le x y ↔ x = y ∨ y = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl (Option.some.inj hk)
    | succ k =>
      right
      rw [ancestor_succ] at hk
      cases hz : cherry.ancestor k x with
      | none => simp [hz] at hk
      | some p =>
        rw [hz] at hk
        change (if p = 0 then none else some (0 : Fin 3)) = some y at hk
        split at hk
        · contradiction
        · exact (Option.some.inj hk).symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact cherry.reach_root x

private theorem cherry_common {x y v : Fin 3} (hne : x ≠ y)
    (hx : cherry.Le x v) (hy : cherry.Le y v) : v = 0 := by
  rcases (cherry_le _ _).mp hx with h | h
  · exact ((cherry_le _ _).mp hy).resolve_left (fun h' => hne (h.trans h'.symm))
  · exact h

-- Distinct species leaves: the root is a consistent speciation and displays the one edge.
example : ConsistentWithSpecies cherry id (⊤ : SimpleGraph {v // cherry.IsLeaf v}) := by
  refine ⟨3, cherry, Equiv.refl _, {0}, ?_, id, id, fun _ => rfl, ?_, ?_⟩
  · constructor
    · intro u hu hl
      exact (cherry_leaf u).mp hl (Set.mem_singleton_iff.mp hu)
    · intro x y
      constructor
      · intro hxy
        have hne : x ≠ y := hxy
        refine ⟨hne, 0, rfl, cherry.reach_root x.val, cherry.reach_root y.val, ?_⟩
        intro v hx hy
        exact (cherry_le _ _).2 (.inr (cherry_common (fun h => hne (Subtype.ext h)) hx hy))
      · exact fun h => h.1
  · refine ⟨fun _ _ => rfl, ?_⟩
    intro u hu
    rcases eq_or_ne u 0 with rfl | h
    · refine ⟨fun c _ => cherry.reach_root c, fun v hv => ?_⟩
      exact (cherry_le _ _).2 (.inr (cherry_common (x := 1) (y := 2) (by decide)
        (hv 1 (by simp [cherry_children])) (hv 2 (by simp [cherry_children]))))
    · exact (hu ((cherry_leaf _).2 h)).elim
  · intro u hu a ha b hb hab hle
    rcases (cherry_le a b).mp hle with h | h
    · exact hab h
    · have hu' := Set.mem_singleton_iff.mp hu
      subst u
      subst b
      simp [cherry_children] at hb

-- Same species leaf on the same species tree: no gene tree can consistently display this edge.
example : ¬ ConsistentWithSpecies cherry (fun _ : Fin 2 => ⟨1, (cherry_leaf 1).2 (by decide)⟩)
    ⊤ := by
  classical
  rintro ⟨n, G, gene, spec, hd, lab, M, hlab, hM, hspec⟩
  have hbelow : ∀ u, cherry.Le (M u) 1 := by
    apply descendants_induction G
    intro u ih
    by_cases hu : G.IsLeaf u
    · obtain ⟨x, hx⟩ := gene.surjective ⟨u, hu⟩
      have hg : (gene x).val = u := congrArg Subtype.val hx
      rw [hM.1 u hu, ← hg, hlab x]
      exact ⟨0, rfl⟩
    · exact (hM.2 u hu).2 1 ih
  have heq (u) : M u = 1 := ((cherry_le _ _).mp (hbelow u)).resolve_right (by decide)
  have edge : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  obtain ⟨u, hu, _⟩ := ((hd.2 0 1).mp edge).2
  have hint := hd.1 u hu
  have hcard : (G.children u).card = 2 := (G.binary u).resolve_left
    (fun h => hint (Finset.card_eq_zero.mp h))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (G.children u).card by omega)
  apply hspec u hu a ha b hb hab
  rw [heq a, heq b]
  exact ⟨0, rfl⟩

-- The formal infimum is infinite on an empty family: a finite rooted tree has a leaf.
open scoped ENNReal in
example (s : Fin 0 → {v // oneLeaf.IsLeaf v}) (R : SimpleGraph (Fin 0))
    (w : Sym2 (Fin 0) → ℝ≥0∞) : minWEC oneLeaf s R w = ⊤ := by
  apply top_unique
  refine le_iInf fun H => le_iInf fun h => ?_
  obtain ⟨_, G, gene, _⟩ := h
  apply False.elim
  refine descendants_induction G (fun _ => False) ?_ G.root
  intro u ih
  by_cases hu : G.IsLeaf u
  · exact Fin.elim0 (gene.symm ⟨u, hu⟩)
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (show G.children u ≠ ∅ from hu)
    exact ih c hc
