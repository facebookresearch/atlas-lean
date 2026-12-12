/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PrincipalComponentTreeLines

/-!
# Tests for principal component tree-lines

On the support tree with root `0`, a leaf child `1` and a child `2` whose only child is `3`, with
starting tree `{0}` and weights `1, 1, 2` on `1, 2, 3`, the bottom-up scan returns the path
`2, 3` of weight `3`, visits the nodes in postorder and performs `49` operations, within the bound
`14 · 4`. With one data tree, the whole support tree, all hypotheses of the main theorem hold
together, and it gives the scan's path as the first principal component tree-line.

## References

* B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron, "A principal component analysis for
  trees", arXiv:0810.0944 (2008), Theorem 2.1, https://doi.org/10.48550/arXiv.0810.0944.
-/

namespace DomainsTest.Biology.PrincipalComponentTreeLines

open WantedExt.Biology.PrincipalComponentTreeLinesWanted

/-- The support tree with root `0`, children `1` and `2`, and `3` the left child of `2`. -/
private def S : SupportTree ℕ :=
  .node 0 (.node 1 .empty .empty) (.node 2 (.node 3 .empty .empty) .empty)

private def weight : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ => 0

private def startTable (v : ℕ) : Bool := decide (v = 0)

example : S.postorder = [1, 3, 2, 0] := rfl

example : (bottomUp startTable weight S).value.best.path = [2, 3] := rfl

example : (bottomUp startTable weight S).value.best.score = 3 := rfl

example : (bottomUp startTable weight S).trace.filterMap visited = S.postorder := rfl

example : (bottomUp startTable weight S).trace.length = 49 := rfl

example : distance ({0, 1} : Finset ℕ) {0, 2, 3} = 3 := by decide

example : pathWeight weight [2, 3] = 3 := by decide

/-- The data set with one tree, the whole support tree. -/
private def data : Fin 1 → Finset ℕ := fun _ => S.nodes

private theorem child_cases {v w : ℕ} (h : S.Child v w) :
    (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (v = 2 ∧ w = 3) := by
  simp [S, SupportTree.Child, SupportTree.root] at h
  omega

private theorem isTree_nodes : IsTree S S.nodes := by
  refine ⟨subset_rfl, ⟨0, rfl, by decide⟩, fun v w h _ => ?_⟩
  rcases child_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

private theorem isTree_base : IsTree S {0} := by
  refine ⟨by decide, ⟨0, rfl, by decide⟩, fun v w h hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  rcases child_cases h with ⟨-, h | h⟩ | ⟨-, h⟩ <;> omega

example : (bottomUp startTable (componentWeight data []) S).value.best.path = [2, 3] := by
  decide

/-- On the four-node tree with one data tree, starting tree `{0}` and no earlier components, all
hypotheses of the theorem hold together, and the scan's path `2, 3` is the first principal
component tree-line. -/
example :
    IsPrincipal S data {0} [] (bottomUp startTable (componentWeight data []) S).value.best.path :=
  ((principalComponent_iff_maximumWeight_and_linearPass 1 (by decide) S (by decide) data
    (by decide) (fun _ => isTree_nodes) {0} isTree_base (by decide) 1 le_rfl [] rfl
    (fun j => j.elim0)).2 startTable (componentWeight data []) (by decide)
    (fun _ _ => rfl)).1

/-- The scan's path is a principal component tree-line. -/
example {α : Type} [DecidableEq α] (n : ℕ) (hn : 0 < n) (S : SupportTree α)
    (hlabels : S.postorder.Nodup) (T : Fin n → Finset α) (hsupport : S.nodes = support T)
    (hT : ∀ i, IsTree S (T i)) (base : Finset α) (hbase : IsTree S base)
    (hcommon : ∀ i, base ⊆ T i) (k : ℕ) (hk : 1 ≤ k) (previous : List (List α))
    (hcount : previous.length = k - 1) (hprevious : Sequential S T base previous)
    (inside : α → Bool) (w : α → ℕ) (hinside : ∀ v ∈ S.nodes, inside v = decide (v ∈ base))
    (hw : ∀ v ∈ S.nodes, w v = componentWeight T previous v) :
    IsPrincipal S T base previous (bottomUp inside w S).value.best.path :=
  ((principalComponent_iff_maximumWeight_and_linearPass n hn S hlabels T hsupport hT base hbase
    hcommon k hk previous hcount hprevious).2 inside w hinside hw).1

end DomainsTest.Biology.PrincipalComponentTreeLines
