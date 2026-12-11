/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Reconstruction from unordered edge reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan explains uniqueness through
disjoint observations for ordinary substitutions. These lossless but unordered local reports form
a different deterministic channel.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnorderedEdgeReadReconstruction
variable {V A : Type*}

/-- **Two labelings yield the same unoriented pair at each edge.** The identities of
the endpoints are known but the two reported symbols have lost their orientation. Either
alignment is allowed separately on each edge, including the repeated-symbol case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source compares possible received
reports. These reports contain unordered pairs, not ordinary single coordinates. -/
def agrees (E : V → V → Prop) (x y : V → A) := ∀ u v,E u v →
  (x u=y u ∧ x v=y v) ∨ (x u=y v ∧ x v=y u)

/-- **Pinning one site fixes the reconstruction.** Assume each vertex can be reached
from a chosen root by following edges. Among labelings compatible with the reports, the
root symbol determines every vertex, without restricting alphabet size. For an undirected
graph use the symmetric edge relation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan describes uniqueness in terms of
observations. Here agreement propagates along a path because its two unordered pairs agree. -/
theorem pinned (E : V → V → Prop) (o : V) (connected : ∀ v, Relation.ReflTransGen E o v)
    (x y : V → A) (h : agrees E x y) (root : x o = y o) : x=y := by
  funext v; induction connected v with
  | refl => exact root
  | tail _ edge ih => rcases h _ _ edge with same|swap
                      · exact same.2
                      · exact swap.2.trans (ih.symm.trans swap.1)

open Classical in
/-- **Complete ambiguity criterion.** On a rooted connected graph, the reports have a distinct
reconstruction
iff there is one other symbol such that every edge reports exactly it and the root symbol.
In that case exchange the two symbols globally. If there is an edge from the root,
the next result also excludes any third reconstruction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Proposition 5.5 uses ambiguity of
observations to discuss decoding. The global alternating-symbol characterization for this channel
is derived here. -/
theorem ambiguity (E : V → V → Prop) (o : V) (connected : ∀ v, Relation.ReflTransGen E o v)
    (x : V → A) :
    (∃ y : V → A,agrees E x y ∧ x ≠ y) ↔ ∃ b : A,b ≠ x o ∧ ∀ u v,E u v →
      (x u=x o ∧ x v=b) ∨ (x u=b ∧ x v=x o) := by
  classical
  constructor
  · rintro ⟨y,h,neq⟩; have diff : x o ≠ y o := fun e ↦ neq (pinned E o connected x y h e)
    refine ⟨y o,diff.symm,?_⟩
    have orient v : (x v=x o ∧ y v=y o) ∨ (x v=y o ∧ y v=x o) := by
      induction connected v with
      | refl => exact Or.inl ⟨rfl,rfl⟩
      | tail _ e ih => rcases h _ _ e with same|swap <;> grind
    intro u v edge; have z := orient u; rcases h u v edge with same|swap <;> grind
  · rintro ⟨b,ne,edges⟩; let y := fun v ↦ if x v=x o then b else x o
    refine ⟨y,?_,fun eq ↦ ne (by simpa [y] using (congrFun eq o).symm)⟩
    intro u v edge; right; rcases edges u v edge with h|h <;> simp [y,h.1,h.2,ne]

/-- **At most two reconstructions.** With root reachability and an observed incident
edge, any three labelings giving the same reports contain two equal labelings. This counts
entire assignments, not just the choices on one edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source relates uniqueness to lists.
The bound of two here uses the specific unoriented observation channel and connectivity. -/
theorem atMostTwo (E : V → V → Prop) (o : V) (connected : ∀ v, Relation.ReflTransGen E o v)
    (neighbor : ∃ v, E o v) (x y z : V → A) (hy : agrees E x y) (hz : agrees E x z) :
    x=y ∨ x=z ∨ y=z := by
  obtain ⟨v,e⟩ := neighbor
  by_cases a : x o=y o
  · exact Or.inl (pinned E o connected x y hy a)
  by_cases b : x o=z o
  · exact Or.inr (Or.inl (pinned E o connected x z hz b))
  have yz : agrees E y z := by
    intro i j edge; have h := hy i j edge; have k := hz i j edge; grind
  apply Or.inr; apply Or.inr; apply pinned E o connected y z yz
  have h := hy o v e; have k := hz o v e; grind

end MathlibExt.InformationTheory.UnorderedEdgeReadReconstruction
