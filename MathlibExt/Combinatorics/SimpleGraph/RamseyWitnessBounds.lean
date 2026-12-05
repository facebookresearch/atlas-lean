/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey

/-!
# Witnesses and bounds for classical graph Ramsey numbers

The definition of `SimpleGraph.graphRamsey` uses copies of complete graphs in a graph and
its complement. The lemmas here express the same forcing property in terms of cliques and
independent sets, and allow one finite forcing instance or one counterexample to bound the
existing Ramsey number.
-/

public section

namespace SimpleGraph

private theorem completeGraph_contained_iff_clique {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    IsContained (completeGraph (Fin s)) G ↔ ∃ A : Finset V, G.IsNClique s A := by
  classical
  rw [← not_cliqueFree_iff_top_isContained]
  simp only [CliqueFree, not_forall, not_not]

/-- The classical Ramsey property for `(s,t)` on `N` vertices says that every graph has an
`s`-clique or a `t`-element independent set. -/
theorem classicalRamsey_iff_clique_or_independent (s t N : ℕ) :
    classicalRamsey s t N ↔ ∀ G : SimpleGraph (Fin N),
      (∃ A : Finset (Fin N), G.IsNClique s A) ∨
        (∃ B : Finset (Fin N), G.IsNIndepSet t B) := by
  simp only [classicalRamsey, completeGraph_contained_iff_clique, isNClique_compl]

/-- If at least one finite order forces an `s`-clique or a `t`-element independent set,
then the classical Ramsey number is at most `N` exactly when `N` forces it too. The finite
forcing witness rules out the empty-infimum case in the definition. -/
theorem graphRamsey_le_iff_classicalRamsey {s t N : ℕ}
    (hex : ∃ M : ℕ, classicalRamsey s t M) :
    graphRamsey s t ≤ N ↔ classicalRamsey s t N := by
  have hnonempty : ({M : ℕ | classicalRamsey s t M} : Set ℕ).Nonempty := hex
  rw [graphRamsey_eq_sInf]
  refine ⟨fun hle ↦ ?_, fun hforce ↦ Nat.sInf_le hforce⟩
  exact pairRamsey_mono (G := completeGraph (Fin s)) (H := completeGraph (Fin t))
    hle (Nat.sInf_mem hnonempty)

/-- Below a finite classical Ramsey number there is a graph avoiding both the specified clique
size and the specified independent-set size. Conversely, such a graph is a strict lower-bound
witness. -/
theorem lt_graphRamsey_iff_exists_avoiding {s t N : ℕ}
    (hex : ∃ M : ℕ, classicalRamsey s t M) :
    N < graphRamsey s t ↔ ∃ G : SimpleGraph (Fin N),
      (∀ A : Finset (Fin N), ¬G.IsNClique s A) ∧
        (∀ B : Finset (Fin N), ¬G.IsNIndepSet t B) := by
  classical
  rw [← not_le, graphRamsey_le_iff_classicalRamsey hex]
  simp only [classicalRamsey_iff_clique_or_independent, not_forall, not_or, not_exists]

end SimpleGraph
