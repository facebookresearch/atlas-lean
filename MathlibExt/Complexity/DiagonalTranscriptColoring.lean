/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol SimpleGraph

/-- **Coloring by diagonal transcripts.** Suppose a deterministic binary protocol decides
adjacency in a finite simple graph. If its worst-case depth is $d$, the graph admits a proper
coloring with $2^d$ colors. More quantitatively, the square of the vertex count is at most
$2^d$ times the number of ordered nonadjacent vertex pairs, counting the diagonal among them.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Exercises 2.3–2.4, p. 44.
The pair-count form uses the complement of the adjacency relation. -/
theorem diagonal_transcript_coloring {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (P : Protocol V V) (ok : P.Computes (fun x y => decide (G.Adj x y))) :
    G.Colorable (2 ^ P.depth) ∧ Fintype.card V ^ 2 ≤ 2 ^ P.depth *
      (univ.filter fun z : V × V => ¬ G.Adj z.1 z.2).card := by
  classical
  let color (x : V) : P.leaves := ⟨P.transcript x x,P.transcript_mem_leaves x x⟩
  have stable {x y} (h : color x = color y) : ¬ G.Adj x y := by
    have hh := (eq_of_transcript_eq ok
      (congrArg Subtype.val h : P.transcript x x = P.transcript y y)).1
    simpa using hh
  have coloring : G.Coloring (Fin P.leaves.card) := SimpleGraph.Coloring.mk
    (fun x => (Fintype.equivFinOfCardEq (Fintype.card_coe _) (color x))) (fun h e =>
      stable ((Fintype.equivFinOfCardEq (Fintype.card_coe _)).injective e) h)
  refine ⟨SimpleGraph.Colorable.mono P.card_leaves_le ⟨coloring⟩,?_⟩
  let part (t : P.leaves) := univ.filter fun x => color x = t
  have total : (∑ t, (part t).card) = Fintype.card V := by
    simpa [part] using sum_card_fiberwise_eq_card_filter (s := (univ : Finset V)) (t := univ) color
  let pairs (t : P.leaves) := part t ×ˢ part t
  have cover : univ.biUnion pairs ⊆ univ.filter (fun z : V × V => ¬ G.Adj z.1 z.2) := by
    intro z hz; obtain ⟨t,_,h⟩ := mem_biUnion.mp hz; obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_univ _,stable ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
  have sumsq : (∑ t, (part t).card^2) ≤ (univ.filter fun z : V × V => ¬ G.Adj z.1 z.2).card := by
    have eq : (univ.biUnion pairs).card = ∑ t, (pairs t).card := card_biUnion (by
      intro t _ u _ ne; apply Finset.disjoint_left.mpr; intro z ht hu
      exact ne ((mem_filter.mp (mem_product.mp ht).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hu).1).2))
    simpa only [eq,pairs,card_product,sq] using card_le_card cover
  calc _ = (∑ t, (part t).card)^2 := by rw [total]
       _ ≤ _ := sq_sum_le_card_mul_sum_sq
       _ ≤ _ := Nat.mul_le_mul (by simpa using P.card_leaves_le) sumsq

end MathlibExt.Computability.CommunicationComplexity
