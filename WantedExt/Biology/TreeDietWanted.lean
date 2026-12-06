/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TreeDietCorrectness

/-! # Tree-diet and its coloring dynamic program -/

@[expose] public section

namespace WantedExt.Biology.TreeDietWanted

open Domains.Biology.ComputationalBiology.TreeDiet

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
public theorem_wanted treeDiet_coloring_dynamicProgram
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

end WantedExt.Biology.TreeDietWanted
