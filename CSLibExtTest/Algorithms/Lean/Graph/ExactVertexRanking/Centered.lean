/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking.Centered

/-! Centered and ranked are not the same condition on a fixed ordered labeling. -/

namespace Cslib.Algorithms.Lean.ExactVertexRanking.CenteredTests

open SimpleGraph MetaMathlibExt.Complexity.NPComplete.VertexRanking

private abbrev G := fromRel (fun x y : Fin 3 => x = 1 ∧ y ≠ 1)
private def c (x : Fin 3) : Fin 2 := if x = 1 then 0 else 1
private def φ : G.Coloring (Fin 2) := Coloring.mk c (by decide)

-- The center has the smaller label. Every connected set containing it has a unique 0.
-- Any other nonempty connected set is a singleton, since no two leaves are adjacent.
private theorem center : IsCentered φ := by
  intro s hc; by_cases mid : (1 : Fin 3) ∈ s
  · refine ⟨1,mid,?_⟩; intro x _ eq; change c x = c 1 at eq
    by_contra ne; simp [c,ne] at eq
  · obtain ⟨q⟩ := hc.nonempty; refine ⟨q,q.property,?_⟩
    intro v hv _; obtain ⟨p⟩ := hc.preconnected (⟨v,hv⟩ : s) q
    have same {x y : s} (w : (G.induce s).Walk x y) : x = y := by
      cases w with
      | nil => rfl
      | @cons x y z edge rest =>
        have e : G.Adj x.val y.val := edge
        rcases (fromRel_adj ..).mp e with ⟨_,⟨x1,_⟩ | ⟨y1,_⟩⟩
        · exact (mid (x1 ▸ x.property)).elim
        · exact (mid (y1 ▸ y.property)).elim
    exact congrArg Subtype.val (same p)

example : IsCentered φ ∧ ¬ IsVertexRanking G c := by
  refine ⟨center,?_⟩; intro h
  let p : G.Walk 0 2 := .cons (v := 1) (by decide) (.cons (by decide) .nil)
  have path : p.IsPath := by rw [Walk.isPath_def]; decide
  obtain ⟨z,_,gt⟩ := h p path (by decide) (by decide)
  have bound := (c z).isLt; change 1 < (c z).val at gt; omega

end Cslib.Algorithms.Lean.ExactVertexRanking.CenteredTests
