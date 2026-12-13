/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card

/-!
# The two-star obstruction to strong edge coloring

Edges with a shared endpoint, or with adjacent endpoints, must have different colors.
Across an edge $uv$, the two endpoint stars therefore require $d(u)+d(v)-1$ distinct
colors: their only common member is $uv$ itself. This lower bound needs no acyclicity.
-/

public section

namespace Cslib.Algorithms.Lean.TreeStrongEdgeColoring

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- **Strong coloring of the original undirected edges.** Distinct edges of the same
color may neither meet nor have endpoints joined by an edge of the graph. Quantifying
over both orientations of each unordered edge checks every pair of endpoints.

Source: Kloks, Ung and Wang, [§1, Definitions 1–2](https://arxiv.org/pdf/1110.3583v2#page=2), for the strong
chromatic index and its induced-matching color classes. -/
@[expose] def Strong (c : Sym2 (Fin n) → ℕ) : Prop := ∀ u x v y, G.Adj u x → G.Adj v y →
  (u = v ∨ G.Adj u v) → c s(u,x) = c s(v,y) → s(u,x) = s(v,y)

/-- **Palette of an edge labeling.** Every original edge receives a color strictly
below the supplied size. Values of the labeling away from edges are immaterial.

Source: Kloks et al., [§1, Definitions 1–2](https://arxiv.org/pdf/1110.3583v2#page=2), for a coloring of
the edges; colors are numbered from zero here. -/
@[expose] def Uses (k : ℕ) (c : Sym2 (Fin n) → ℕ) : Prop := ∀ u v, G.Adj u v → c s(u,v) < k


/-- **Strong color classes are exactly induced matchings.** Within each class an
incident vertex has only one partner. Moreover every original edge joining two vertices
incident to the class is itself in the class. Conversely these matching and inducedness
conditions on all classes make the entire labeling strong.

Source: Kloks, Ung and Wang, [§1, Definitions 1–2, printed p. 1](https://arxiv.org/pdf/1110.3583v2#page=2),
for the induced-matching partition characterization. -/
theorem strong_iff_classes (c : Sym2 (Fin n) → ℕ) : Strong G c ↔ ∀ i : ℕ,
    (∀ u x y, G.Adj u x → G.Adj u y → c s(u,x) = i → c s(u,y) = i → x = y) ∧
    (∀ u v, G.Adj u v → (∃ x, G.Adj u x ∧ c s(u,x) = i) →
      (∃ y, G.Adj v y ∧ c s(v,y) = i) → c s(u,v) = i) := by
  constructor
  · intro h i; constructor
    · intro u x y ax ay ex ey
      have edge := h _ _ _ _ ax ay (.inl rfl) (ex.trans ey.symm)
      exact (Sym2.eq_iff.mp edge).elim And.right (fun h => h.2.trans h.1)
    · rintro u v uv ⟨x,ax,ex⟩ ⟨y,ay,ey⟩
      have edge := h _ _ _ _ ax ay (.inr uv) (ex.trans ey.symm)
      rcases Sym2.eq_iff.mp edge with ⟨bad,_⟩ | ⟨_,rfl⟩
      · exact (uv.ne bad).elim
      · exact ex
  · intro classes u x v y ax ay near eq
    obtain ⟨unique,induced⟩ := classes (c s(u,x))
    rcases near with rfl | uv
    · exact congrArg (fun t => s(u,t)) (unique u x y ax ay rfl eq.symm)
    · have join := induced _ _ uv ⟨x,ax,rfl⟩ ⟨y,ay,eq.symm⟩
      have first := unique _ _ _ ax uv rfl join
      have rev : c s(v,u) = c s(u,x) := by rwa [Sym2.eq_swap]
      have second := unique _ _ _ ay uv.symm eq.symm rev
      exact Sym2.eq_iff.mpr (.inr ⟨second.symm,first⟩)

/-- **Restrict a bounded palette to the actual edges.** Turn the labeling of unordered
pairs into a Mathlib edge labeling with colors in the finite palette, dropping values on
nonedges. This works even when the palette is empty.

Source: Kloks et al., [§1, Definition 2](https://arxiv.org/pdf/1110.3583v2#page=2), for
coloring original edges. The finite-palette adapter is given here. -/
@[expose] def edgeLabeling {c} {k} (h : Uses G k c) : G.EdgeLabeling (Fin k) := fun ⟨e,m⟩ =>
  ⟨c e,by induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeSet.mp m)⟩

/-- **Strong colorings are proper edge colorings.** Restriction of a bounded strong
labeling satisfies the existing proper-edge-coloring predicate on the very same edges.
The converse need not hold because properness alone does not forbid a connecting edge.

Source: Kloks et al., [§1, Definition 2](https://arxiv.org/pdf/1110.3583v2#page=2), for
strong coloring as a strengthening of proper edge coloring. -/
theorem proper_edgeLabeling {c} {k} (h : Strong G c) (small : Uses G k c) :
    MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.IsProperEdgeColoring
      (edgeLabeling G small) := by
  intro v x y ax ay ne eq
  exact ne (((strong_iff_classes G c).mp h (c s(v,x))).1 v x y ax ay rfl (congrArg Fin.val eq).symm)

variable [DecidableRel G.Adj]

/-- **Maximum size of a pair of incident stars.** Maximize the sum of the two endpoint
degrees minus one over all original edges, taking zero if there are none.

Source: Kloks, Ung and Wang, [§2, Theorem 4, (1), printed p. 4](https://arxiv.org/pdf/1110.3583v2#page=5),
for the tree strong chromatic index formula. -/
@[expose] def starBound : ℕ := univ.sup fun u => (G.neighborFinset u).sup fun v =>
  G.degree u + G.degree v - 1

/-- **Every adjacent pair fits the two-star bound.** Each individual endpoint-degree
sum minus one is bounded by the computed maximum.

Source: the maximum in Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5). -/
theorem pair_le {u v : Fin n} (a : G.Adj u v) : G.degree u + G.degree v - 1 ≤ starBound G :=
  (le_sup (f := fun v => G.degree u + G.degree v - 1) ((G.mem_neighborFinset _ _).mpr a)).trans
    (le_sup (s := univ) (f := fun a => (G.neighborFinset a).sup fun b =>
      G.degree a + G.degree b - 1) (mem_univ u))

/-- **One entire star fits the palette.** Isolated vertices require no colors, and for
any other vertex one of its edges witnesses a two-star bound at least its degree.

Source: follows here from Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5). -/
theorem degree_le (u : Fin n) : G.degree u ≤ starBound G := by
  rcases (G.neighborFinset u).eq_empty_or_nonempty with none | ⟨v,h⟩
  · rw [← G.card_neighborFinset_eq_degree,none]; simp
  · have a := (G.mem_neighborFinset _ _).mp h; have bound := pair_le G a
    have pos : 0 < (G.neighborFinset v).card :=
      card_pos.mpr ⟨u,(G.mem_neighborFinset _ _).mpr a.symm⟩
    rw [G.card_neighborFinset_eq_degree] at pos; omega

/-- **Two stars give a lower bound against every strong coloring.** All the edges at
one endpoint, together with the edges other than the common edge at the other endpoint,
need different colors. Thus no strong coloring can use fewer colors than the maximum.

Source: Kloks et al., [§2, proof of Theorem 4, (1)](https://arxiv.org/pdf/1110.3583v2#page=5),
identify the clique bound for trees. This inequality also holds on graphs with cycles. -/
theorem starBound_le {c : Sym2 (Fin n) → ℕ} {k} (ok : Strong G c) (small : Uses G k c) :
    starBound G ≤ k := by
  unfold starBound; apply Finset.sup_le; intro u _; apply Finset.sup_le; intro v m
  have uv := (G.mem_neighborFinset _ _).mp m
  let A := G.neighborFinset u; let B := (G.neighborFinset v).erase u
  let l (x) := c s(u,x); let r (y) := c s(v,y)
  have inj (t) : Set.InjOn (fun x => c s(t,x)) (G.neighborFinset t : Set (Fin n)) := by
    intro x hx y hy eq; have same := ok t x t y ((G.mem_neighborFinset _ _).mp hx)
      ((G.mem_neighborFinset _ _).mp hy) (.inl rfl) eq
    exact (Sym2.eq_iff.mp same).elim And.right (fun h => h.2.trans h.1)
  have ca : (A.image l).card = A.card := card_image_of_injOn (inj u)
  have cb : (B.image r).card = B.card := card_image_of_injOn ((inj v).mono (erase_subset ..))
  have apart : Disjoint (A.image l) (B.image r) := by
    apply Finset.disjoint_left.mpr; intro z lz rz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp lz; obtain ⟨y,hy,eq⟩ := mem_image.mp rz
    have nv := (mem_erase.mp hy).1
    have same := ok u x v y ((G.mem_neighborFinset _ _).mp hx)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2)
      (.inr uv) eq.symm
    rcases Sym2.eq_iff.mp same with ⟨bad,_⟩ | ⟨bad,_⟩
    · exact uv.ne bad
    · exact nv bad.symm
  have sub : A.image l ∪ B.image r ⊆ range k := by
    intro z m; rcases mem_union.mp m with a | b
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact mem_range.mpr (small _ _ ((G.mem_neighborFinset _ _).mp hx))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp b
      exact mem_range.mpr (small _ _ ((G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2))
  have bound := card_le_card sub
  rw [card_union_of_disjoint apart,ca,cb,card_range] at bound
  change (G.neighborFinset u).card + ((G.neighborFinset v).erase u).card ≤ k at bound
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree] at bound
  have pos := card_pos.mpr (show (G.neighborFinset v).Nonempty from
     ⟨u,(G.mem_neighborFinset _ _).mpr uv.symm⟩)
  rw [G.card_neighborFinset_eq_degree] at pos; omega

end Cslib.Algorithms.Lean.TreeStrongEdgeColoring
