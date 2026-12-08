/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDiet
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Domains.Biology.ComputationalBiology.TreeDietCorrectness


/-!
# Tree-diet and its coloring dynamic program

The module path is `Domains.Biology.TreeDiet`; its Tree-diet coloring dynamic program theorem is
`WantedExt.Biology.TreeDietWanted.treeDiet_coloring_dynamicProgram`. The proof combines the
bag-size form of a diet, the diet-as-decomposition lemma, the diet/coloring equivalence, the
dynamic-program correctness at the root, and the table-size and work bounds.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock
FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17:8 (2022),
Definition 1, Proposition 1, Lemma 1, Theorems 6 and 7, and Corollary 1,
https://doi.org/10.1186/s13015-022-00213-z.
-/

@[expose] public section

namespace Domains.Biology.TreeDiet

open Domains.Biology.ComputationalBiology.TreeDiet

-- Exact width gives the bag-size bound used by the counting lemmas.
private theorem bag_card_le_of_width {V : Type*} (T : RootedBagTree V) {tw : ℕ}
    (hwidth : T.width = tw) (i : Fin (T.n + 1)) : (T.bag i).card ≤ tw + 1 := by
  have h1 : (T.maxBagCard : ℤ) = (tw : ℤ) + 1 := by
    unfold RootedBagTree.width at hwidth
    omega
  have hmax : T.maxBagCard = tw + 1 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    exact h1
  have hle : (T.bag i).card ≤ T.maxBagCard := by
    have h := Finset.le_sup (s := Finset.univ)
      (f := fun i : Fin (T.n + 1) => (T.bag i).card) (Finset.mem_univ i)
    simpa [RootedBagTree.maxBagCard] using h
  rwa [hmax] at hle
-- The maximum child count bounds every node's children.
private theorem children_card_le_of_degree {V : Type*} (T : RootedBagTree V) {Δ : ℕ}
    (hdegree : Δ = Finset.univ.sup (fun i : Fin (T.n + 1) => (T.children i).card))
    (i : Fin (T.n + 1)) : (T.children i).card ≤ Δ := by
  rw [hdegree]
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun i : Fin (T.n + 1) => (T.children i).card) (Finset.mem_univ i)
  exact h
-- Empty bags form a tree-diet, as connectedness holds vacuously.
private theorem empty_isTreeDiet {V : Type*} (T : RootedBagTree V) :
    T.IsTreeDiet (fun _ => ∅) := by
  refine ⟨fun i => Finset.empty_subset _, ?_⟩
  intro v i j h1 h2
  have hempty : (T.withBags (fun _ : Fin (T.n + 1) => (∅ : Finset V))).bag i = ∅ := rfl
  rw [hempty] at h1
  exact absurd h1 (Finset.notMem_empty v)
-- Empty bags form a `(tw - tw')`-diet via the bag-size form.
private theorem empty_isDTreeDiet {V : Type*} (T : RootedBagTree V) {tw tw' : ℕ}
    (hwidth : T.width = tw) (hle : tw' ≤ tw) :
    T.IsDTreeDiet (tw - tw') (fun _ => ∅) := by
  rw [T.isDTreeDiet_iff hwidth hle]
  refine ⟨empty_isTreeDiet T, fun i => ?_⟩
  simp
-- A solution exists: minimize lost edges over the nonempty finite diets.
private theorem exists_isTreeDietSolution {V : Type*} [DecidableEq V] [Fintype V]
    (T : RootedBagTree V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {tw tw' : ℕ} (hwidth : T.width = tw) (hle : tw' ≤ tw) :
    ∃ b, T.IsTreeDietSolution G (tw - tw') b := by
  have hmem : (fun _ : Fin (T.n + 1) => (∅ : Finset V)) ∈
      Finset.univ.filter (fun b => T.IsDTreeDiet (tw - tw') b) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact empty_isDTreeDiet T hwidth hle
  have hne : (Finset.univ.filter
      (fun b : Fin (T.n + 1) → Finset V => T.IsDTreeDiet (tw - tw') b)).Nonempty :=
    ⟨_, hmem⟩
  obtain ⟨b, hbmem, hmin⟩ := Finset.exists_min_image _ (fun b : Fin (T.n + 1) → Finset V =>
    ((T.withBags b).lostEdges G).card) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbmem
  refine ⟨b, hbmem, fun b' hb' => ?_⟩
  have hb'mem : b' ∈ Finset.univ.filter (fun b => T.IsDTreeDiet (tw - tw') b) := by
    simp [hb']
  exact hmin b' hb'mem

/-- Tree-Diet reduces the width of a finite tree-decomposition from `tw` to `tw' < tw`
by deleting bag occurrences while preserving their connectedness and minimizing lost edges.
The reduced bags decompose the graph with exactly the lost edges removed. The valid
three-colorings obey rules (R1)–(R4); their green occurrences are precisely the retained bags.
Minimizing lost edges is equivalent to maximizing edges green together in some bag, with
at most `tw' + 1` green vertices per bag. The dynamic program computes this optimum.

Use the source's normalization with an empty root bag, and its convention allowing a vertex
to have no retained occurrence. Vertices and bags are finite, and `T.width = tw` is an exact
width, not merely an upper bound. There are `T.n + 1` bags; `Δ` is their maximum child count,
assumed positive. An empty root can be added without changing the width or feasible diets.

The complexity model is tabulation of the existing recurrence: `dpWork` counts enumerated
cell/assignment/child/compatible-coloring combinations, and `dpCells` counts stored table
entries. The explicit constants give time `O(Δ^(tw+2) * 6^tw * (T.n+1))` and space
`O(3^tw * (T.n+1))` in this operation and table-entry model. For a binary tree the work is
`O(12^tw * (T.n+1))`, fixed-parameter tractable in `tw`. A rooted path is the instance with
at most one child per bag.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock
FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17:8 (2022),
Definition 1, Proposition 1, Lemma 1, Theorems 6 and 7, and Corollary 1,
https://doi.org/10.1186/s13015-022-00213-z. -/
public theorem treeDiet_coloring_dynamicProgram
    {V : Type*} [DecidableEq V] [Fintype V]
    (T : RootedBagTree V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (tw tw' Δ : ℕ) (hT : T.IsTreeDecompositionOf G) (hroot : T.bag 0 = ∅)
    (hwidth : T.width = tw) (htarget : tw' < tw)
    (hdegree : Δ = Finset.univ.sup (fun i : Fin (T.n + 1) => (T.children i).card))
    (hpositive : 1 ≤ Δ) :
    (∀ b : Fin (T.n + 1) → Finset V,
      T.IsDTreeDiet (tw - tw') b ↔
        T.IsTreeDiet b ∧ ∀ i, (b i).card ≤ tw' + 1) ∧
    (∀ b : Fin (T.n + 1) → Finset V, T.IsTreeDiet b →
      (T.withBags b).IsTreeDecompositionOf
        (G.deleteEdges ((T.withBags b).lostEdges G : Set (Sym2 V)))) ∧
    (∀ b : Fin (T.n + 1) → Finset V, T.IsDTreeDiet (tw - tw') b →
      ∃ col : Fin (T.n + 1) → V → Color,
        T.IsValidColoring col ∧ T.greenBag col = b ∧
          ∀ i, (T.greenBag col i).card ≤ tw' + 1) ∧
    (∀ col : Fin (T.n + 1) → V → Color,
      T.IsValidColoring col → (∀ i, (T.greenBag col i).card ≤ tw' + 1) →
      T.IsDTreeDiet (tw - tw') (T.greenBag col) ∧
        (T.IsTreeDietSolution G (tw - tw') (T.greenBag col) ↔
          ∀ col' : Fin (T.n + 1) → V → Color,
            T.IsValidColoring col' → (∀ i, (T.greenBag col' i).card ≤ tw' + 1) →
              (T.realizableEdges G col').card ≤ (T.realizableEdges G col).card)) ∧
    (∃ col : Fin (T.n + 1) → V → Color,
      T.IsValidColoring col ∧ (∀ i, (T.greenBag col i).card ≤ tw' + 1) ∧
        T.IsTreeDietSolution G (tw - tw') (T.greenBag col) ∧
          T.dp G tw' 0 (fun _ => .red) = ((T.realizableEdges G col).card : WithBot ℕ)) ∧
    T.dpWork ≤ 6 * Δ ^ (tw + 2) * 6 ^ tw * (T.n + 1) ∧
    T.dpCells ≤ 3 * 3 ^ tw * (T.n + 1) ∧
    ((∀ i, (T.children i).card ≤ 2) → T.dpWork ≤ 24 * 12 ^ tw * (T.n + 1))
    := by
  have hTconn : T.IsConnectedOccurrences := hT.1
  have hle : tw' ≤ tw := htarget.le
  have hbag : ∀ i, (T.bag i).card ≤ tw + 1 := fun i => bag_card_le_of_width T hwidth i
  have hch : ∀ i, (T.children i).card ≤ Δ := fun i => children_card_le_of_degree T hdegree i
  have c1 : ∀ b : Fin (T.n + 1) → Finset V,
      T.IsDTreeDiet (tw - tw') b ↔ T.IsTreeDiet b ∧ ∀ i, (b i).card ≤ tw' + 1 :=
    fun b => T.isDTreeDiet_iff hwidth hle b
  have c2 : ∀ b : Fin (T.n + 1) → Finset V, T.IsTreeDiet b →
      (T.withBags b).IsTreeDecompositionOf
        (G.deleteEdges ((T.withBags b).lostEdges G : Set (Sym2 V))) :=
    fun b hb => T.isTreeDecompositionOf_deleteEdges G hb
  have c3 : ∀ b : Fin (T.n + 1) → Finset V, T.IsDTreeDiet (tw - tw') b →
      ∃ col : Fin (T.n + 1) → V → Color,
        T.IsValidColoring col ∧ T.greenBag col = b ∧
          ∀ i, (T.greenBag col i).card ≤ tw' + 1 := by
    intro b hbD
    obtain ⟨col, hcol, hgb⟩ := hbD.1.exists_isValidColoring_greenBag_eq hTconn
    have hcard : ∀ i, (b i).card ≤ tw' + 1 := ((T.isDTreeDiet_iff hwidth hle b).1 hbD).2
    refine ⟨col, hcol, hgb, fun i => ?_⟩
    simpa [hgb] using hcard i
  have c4 : ∀ col : Fin (T.n + 1) → V → Color,
      T.IsValidColoring col → (∀ i, (T.greenBag col i).card ≤ tw' + 1) →
      T.IsDTreeDiet (tw - tw') (T.greenBag col) ∧
        (T.IsTreeDietSolution G (tw - tw') (T.greenBag col) ↔
          ∀ col' : Fin (T.n + 1) → V → Color,
            T.IsValidColoring col' → (∀ i, (T.greenBag col' i).card ≤ tw' + 1) →
              (T.realizableEdges G col').card ≤ (T.realizableEdges G col).card) := by
    intro col hcol hbound
    have hDiet : T.IsTreeDiet (T.greenBag col) := hcol.isTreeDiet_greenBag hTconn
    have hD : T.IsDTreeDiet (tw - tw') (T.greenBag col) :=
      (T.isDTreeDiet_iff hwidth hle _).2 ⟨hDiet, hbound⟩
    refine ⟨hD, ?_⟩
    constructor
    · intro hsol col' hcol' hbound'
      have hD' : T.IsDTreeDiet (tw - tw') (T.greenBag col') :=
        (T.isDTreeDiet_iff hwidth hle _).2 ⟨hcol'.isTreeDiet_greenBag hTconn, hbound'⟩
      have hleLost : ((T.withBags (T.greenBag col)).lostEdges G).card ≤
          ((T.withBags (T.greenBag col')).lostEdges G).card := hsol.2 _ hD'
      have hle' : ((T.greenTree col).lostEdges G).card ≤
          ((T.greenTree col').lostEdges G).card := hleLost
      have h1 := (T.greenTree col).card_visibleEdges_add_card_lostEdges G
      have h2 := (T.greenTree col').card_visibleEdges_add_card_lostEdges G
      unfold RootedBagTree.realizableEdges
      omega
    · intro hmax
      refine ⟨hD, fun b' hb' => ?_⟩
      obtain ⟨col', hcol', hgb', hbound'⟩ := c3 b' hb'
      have hleR : (T.realizableEdges G col').card ≤ (T.realizableEdges G col).card :=
        hmax col' hcol' hbound'
      have h1 := (T.greenTree col).card_visibleEdges_add_card_lostEdges G
      have h2 := (T.greenTree col').card_visibleEdges_add_card_lostEdges G
      have hL : (T.greenTree col').lostEdges G = (T.withBags b').lostEdges G := by
        rw [RootedBagTree.greenTree, hgb']
      unfold RootedBagTree.realizableEdges at hleR
      change ((T.greenTree col).lostEdges G).card ≤ ((T.withBags b').lostEdges G).card
      rw [← hL]
      omega
  have c5 : ∃ col : Fin (T.n + 1) → V → Color,
      T.IsValidColoring col ∧ (∀ i, (T.greenBag col i).card ≤ tw' + 1) ∧
        T.IsTreeDietSolution G (tw - tw') (T.greenBag col) ∧
          T.dp G tw' 0 (fun _ => .red) = ((T.realizableEdges G col).card : WithBot ℕ) := by
    obtain ⟨b, hbSol⟩ := exists_isTreeDietSolution T G hwidth hle
    obtain ⟨col, hcol, hgb, hbound⟩ := c3 b hbSol.1
    have hSolGreen : T.IsTreeDietSolution G (tw - tw') (T.greenBag col) := by
      rw [hgb]
      exact hbSol
    have hdp := T.dp_root_eq_card_sub_card_lostEdges hTconn hroot G hwidth htarget hbSol
    have hpart := (T.greenTree col).card_visibleEdges_add_card_lostEdges G
    have hL : (T.greenTree col).lostEdges G = (T.withBags b).lostEdges G := by
      rw [RootedBagTree.greenTree, hgb]
    have hcard : (T.realizableEdges G col).card =
        G.edgeFinset.card - ((T.withBags b).lostEdges G).card := by
      unfold RootedBagTree.realizableEdges
      rw [hL] at hpart
      omega
    refine ⟨col, hcol, hbound, hSolGreen, ?_⟩
    rw [hdp, hcard]
  have c6 : T.dpWork ≤ 6 * Δ ^ (tw + 2) * 6 ^ tw * (T.n + 1) :=
    T.dpWork_le hbag hpositive hch
  have c7 : T.dpCells ≤ 3 * 3 ^ tw * (T.n + 1) := by
    have h := T.dpCells_le hbag
    have heq : 3 ^ (tw + 1) * (T.n + 1) = 3 * 3 ^ tw * (T.n + 1) := by
      rw [pow_succ]
      ring
    simpa [heq] using h
  have c8 : (∀ i, (T.children i).card ≤ 2) → T.dpWork ≤ 24 * 12 ^ tw * (T.n + 1) :=
    fun h2 => T.dpWork_le_of_binary hbag h2
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩

end Domains.Biology.TreeDiet
