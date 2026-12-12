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
`14 · 4`. The main theorem then gives the scan's path as a principal component.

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
