/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Tactic.Linarith

/-!
# Maximum adjacency orderings

On a finite vertex type `V` with decidable equality, an ordering `Fin (n + 2) ≃ V` of all
vertices is maximum adjacency for a symmetric submodular real set function if each vertex
minimizes the score of adding it to the strict prefix, minus its singleton value, among all
vertices still available. Its designated pendent pair is the penultimate and last vertex in that
order. For the cut capacity of a symmetric nonnegative real weight matrix, the same orderings
maximize total weight to the prefix at each step. The first vertex is arbitrary and ties are
allowed. The minimum-cut property of the pair is not asserted here.

## References

* Mechthild Stoer and Frank Wagner, *A Simple Min-Cut Algorithm*, Journal of the ACM 44(4)
  (1997), 585–591, §2, `MinimumCutPhase`.
* Maurice Queyranne, *Minimizing symmetric submodular functions*, Mathematical Programming
  82(1–2) (1998), 3–12, greedy ordering in the pendent-pair subroutine.
* Michel X. Goemans and José A. Soto, *Algorithms for Symmetric Submodular Function Minimization
  under Hereditary Constraints and Generalizations*, SIAM Journal on Discrete Mathematics 27(2)
  (2013), 1123–1145, §4.1, equation (4.2).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MaxNTimesCoverage (IsSubmodular isSubmodular_iff_monotoneOn_singleton_deficit)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
  (cutCapacity cutCapacity_compl_of_symmetric cutCapacity_insert_sub_singleton
    cutCapacity_singleton_deficit_mono)

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **Maximum adjacency ordering with its pendent pair.** Let `V` be a finite vertex type
with decidable equality and `order : Fin (n + 2) ≃ V` an ordering of its vertices. Write `Pᵢ` for
the vertices strictly before position `i`. The real set function `f` must be symmetric under
complement and submodular. Then `order` is maximum adjacency with designated pair `pendent` if
`pendent` is the pair of penultimate and last vertices, in that order, and for each `i` and
`j ≥ i` the score $f(P_i \cup \{\mathrm{order}(i)\}) - f(\{\mathrm{order}(i)\})$ is at most the
corresponding score for `order j` against the same prefix. At the first step the scores are all
zero; ties are permitted. This is the greedy ordering of Queyranne's pendent-pair subroutine
(*Minimizing symmetric submodular functions*, 1998), restated by Goemans and Soto in §4.1,
equation (4.2). -/
def IsMaximumAdjacencyOrdering (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V)
    (pendent : V × V) : Prop :=
  (∀ S, f S = f (univ \ S)) ∧ IsSubmodular f ∧
  pendent = (order (Fin.last n).castSucc, order (Fin.last (n + 1))) ∧
  ∀ i j, i ≤ j →
    let P := (univ.filter (· < i)).image order
    f (insert (order i) P) - f {order i} ≤ f (insert (order j) P) - f {order j}

/-- **Only nontrivial maximum adjacency comparisons are needed.** Let `V` be a finite vertex
type with decidable equality, `f` a real set function, and `order : Fin (n + 2) ≃ V`. An
ordering with designated pair `pendent` is maximum adjacency precisely when `f` is symmetric
and submodular, `pendent` is the ordered pair of its last two vertices, and the score inequality
holds at each positive position `i` against each strictly later position `j`. A comparison
against the same position is reflexive, and at position zero all scores vanish. -/
theorem isMaximumAdjacencyOrdering_iff_nontrivial_steps (f : Finset V → ℝ)
    (order : Fin (n + 2) ≃ V) (pendent : V × V) :
    IsMaximumAdjacencyOrdering f order pendent ↔
    (∀ S, f S = f (univ \ S)) ∧ IsSubmodular f ∧
    pendent = (order (Fin.last n).castSucc, order (Fin.last (n + 1))) ∧
    ∀ i j, 0 < i → i < j →
      let P := (univ.filter (· < i)).image order
      f (insert (order i) P) - f {order i} ≤ f (insert (order j) P) - f {order j} := by
  constructor
  · rintro ⟨hsym, hsub, hp, h⟩
    exact ⟨hsym, hsub, hp, fun i j _ hij => h i j hij.le⟩
  · rintro ⟨hsym, hsub, hp, h⟩
    refine ⟨hsym, hsub, hp, fun i j hij => ?_⟩
    obtain rfl | hij := eq_or_lt_of_le hij
    · exact le_rfl
    by_cases hi : i = 0
    · subst i
      simp
    · exact h i j (Fin.pos_iff_ne_zero.mpr hi) hij

/-- **Maximum adjacency equals maximum prefix weight for graph cuts.** Let `V` be a finite
vertex type with decidable equality, `order : Fin (n + 2) ≃ V` an ordering of its vertices and
`w` a symmetric, nonnegative real weight matrix (zero for missing edges; parallel edge weights
are added). For the cut capacity of `w`, `order` is maximum adjacency with pair `pendent` if and
only if `pendent` is its penultimate and last vertex, in that order, and at every step `i`,
`order i` has at least as much total weight to the vertices strictly before `i` as each
`order j` with `i ≤ j`. Diagonal weights are ignored, the first vertex is arbitrary, and ties
are allowed. This is Stoer and Wagner's `MinimumCutPhase` (*A Simple Min-Cut Algorithm*, §2). -/
theorem isMaximumAdjacencyOrdering_cutCapacity_iff {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hw : ∀ u v, 0 ≤ w u v)
    (order : Fin (n + 2) ≃ V) (pendent : V × V) :
    IsMaximumAdjacencyOrdering (cutCapacity w) order pendent ↔
    pendent = (order (Fin.last n).castSucc, order (Fin.last (n + 1))) ∧
    ∀ i j, i ≤ j →
      let P := (univ.filter (· < i)).image order
      (∑ v ∈ P, w (order j) v) ≤ ∑ v ∈ P, w (order i) v := by
  have hsub := (isSubmodular_iff_monotoneOn_singleton_deficit (cutCapacity w)).mpr
    (cutCapacity_singleton_deficit_mono hsym hw)
  unfold IsMaximumAdjacencyOrdering
  rw [and_iff_right (cutCapacity_compl_of_symmetric hsym), and_iff_right hsub]
  refine and_congr_right fun _ => ?_
  let pref (i : Fin (n + 2)) := (univ.filter (· < i)).image order
  have hscore (i j : Fin (n + 2)) (hij : i ≤ j) :
      (cutCapacity w (insert (order i) (pref i)) - cutCapacity w {order i} ≤
        cutCapacity w (insert (order j) (pref i)) - cutCapacity w {order j}) ↔
      (∑ v ∈ pref i, w (order j) v) ≤ ∑ v ∈ pref i, w (order i) v := by
    have hnot (k : Fin (n + 2)) (hik : i ≤ k) : order k ∉ pref i := by
      intro h
      obtain ⟨l, hl, heq⟩ := mem_image.mp h
      exact (not_lt_of_ge hik) (order.injective heq ▸ (mem_filter.mp hl).2)
    rw [cutCapacity_insert_sub_singleton hsym (hnot i le_rfl),
      cutCapacity_insert_sub_singleton hsym (hnot j hij)]
    constructor <;> intro h <;> linarith only [h]
  exact ⟨fun h i j hij => (hscore i j hij).mp (h i j hij),
    fun h i j hij => (hscore i j hij).mpr (h i j hij)⟩

end Cslib.Algorithms.Lean.Graph
