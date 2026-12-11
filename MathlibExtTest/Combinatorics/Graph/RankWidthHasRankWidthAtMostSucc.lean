/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.RankWidthHasRankWidthAtMostSucc

/-!
# Tests for rank-width and tree-width

These examples apply the tree-width bound to every finite tree, a nine-vertex path, a
six-vertex edgeless graph, and graphs with at most one vertex. The path cannot satisfy
the tree-width-zero hypothesis.

## References

* S. Oum, *Rank-width is less than or equal to branch-width*, J. Graph Theory 57 (2008)
  239–244, source of the theorem and separator argument.
* S. Oum, *Rank-width: algorithmic and structural results*, Discrete Appl. Math. 231 (2017)
  15–24, arXiv:1601.03800v2, Section 4.2.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Graph.RankWidthHasRankWidthAtMostSucc

open _root_.SimpleGraph

example : (pathGraph 9).HasRankWidthAtMost 2 :=
  (isTree_pathGraph.mpr (by decide)).hasTreewidthAtMost_one.hasRankWidthAtMost_succ

example : ¬(pathGraph 9).HasTreewidthAtMost 0 :=
  not_hasTreewidthAtMost_zero_of_adj (u := 0) (v := 1) (by simp [pathGraph_adj])

example : (⊥ : SimpleGraph (Fin 6)).HasRankWidthAtMost 1 := by
  let D : (⊥ : SimpleGraph (Fin 6)).TreeDecomposition :=
    { ι := Fin 6
      T := pathGraph 6
      isTree := isTree_pathGraph.mpr (by decide)
      bag := fun t => {t}
      cover := fun v => ⟨v, rfl⟩
      edge_mem := fun _ _ h => False.elim h
      coherent := fun t₁ t₃ t₂ p hp ht₂ x hx => by
        have hx₁ : x = t₁ := hx.1
        have hx₃ : x = t₃ := hx.2
        have ht₁₃ : t₁ = t₃ := hx₁.symm.trans hx₃
        have hnil : p.Nil := hp.nil_iff_eq.mpr ht₁₃
        cases hnil
        have ht₂₁ : t₂ = t₁ := by simpa using ht₂
        simpa only [ht₂₁] using hx.1 }
  have h : (⊥ : SimpleGraph (Fin 6)).HasTreewidthAtMost 0 :=
    ⟨D, fun t => by simp [D]⟩
  exact h.hasRankWidthAtMost_succ

example {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsTree) :
    G.HasRankWidthAtMost 2 :=
  h.hasTreewidthAtMost_one.hasRankWidthAtMost_succ

example (G : SimpleGraph (Fin 0)) : G.HasRankWidthAtMost 1 :=
  (hasTreewidthAtMost_of_encard_le G (k := 0) (by simp)).hasRankWidthAtMost_succ

example (G : SimpleGraph (Fin 1)) : G.HasRankWidthAtMost 1 :=
  (hasTreewidthAtMost_of_encard_le G (k := 0) (by simp)).hasRankWidthAtMost_succ

end MathlibExtTest.Combinatorics.Graph.RankWidthHasRankWidthAtMostSucc
