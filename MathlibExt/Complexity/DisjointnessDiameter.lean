/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open SimpleGraph

private abbrev Spot (n : ℕ) := Option (Bool × Fin n)
/-- **Within-side links for the diameter graph.** Apart from loops, two vertices on one side
are joined unless they lie in opposite cliques at an excluded ordered pair. The hub is linked
to all other vertices.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 9, Claim 9.2, pp. 106–108, Figure 9.1. -/
def localLink {n} (M : Finset (Fin n × Fin n)) :
    Option (Bool × Fin n) → Option (Bool × Fin n) → Prop
  | none, _ | _, none => True
  | some (s,i), some (t,j) => if s = t then True else if s then (j,i) ∉ M else (i,j) ∉ M
private lemma local_symm {n M} (a b : Spot n) : localLink M a b ↔ localLink M b a := by
  rcases a with _ | ⟨s,i⟩ <;> rcases b with _ | ⟨t,j⟩ <;> try rfl
  cases s <;> cases t <;> rfl

/-- **The diameter reduction graph.** Take two copies of a hub and two $n$-vertex cliques.
In each copy connect its hub to every other vertex, and connect opposite cliques except at
pairs in that party's input set. Between the two copies put the matching of corresponding
vertices, including the two hubs.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 9, Claim 9.2, pp. 106–108, Figure 9.1. -/
def diameterGadget {n} (X Y : Finset (Fin n × Fin n)) :
    SimpleGraph (Bool × Option (Bool × Fin n)) where
  Adj u v := u ≠ v ∧ if u.1 = v.1 then localLink (if u.1 then Y else X) u.2 v.2 else u.2 = v.2
  symm := ⟨by
    rintro ⟨s,u⟩ ⟨t,v⟩ ⟨ne,h⟩; refine ⟨ne.symm, ?_⟩
    cases s <;> cases t <;> simp_all only [ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false] <;> exact (local_symm ..).mp h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Disjointness determines the diameter.** For a nonempty index set of size $n$, the
four-clique, two-hub graph encoding two subsets of $[n]^2$ has diameter two if the sets are
disjoint, and three if they intersect. Diameter is measured by shortest-path lengths.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 9, Claim 9.2, pp. 106–108, Figure 9.1. -/
theorem diameter_decides_disjointness {n : ℕ} (hn : 0 < n) (X Y : Finset (Fin n × Fin n)) :
    (diameterGadget X Y).ediam = if Disjoint X Y then 2 else 3 := by
  classical
  let G := diameterGadget X Y
  have near (s : Bool) (a b : Spot n) (h : localLink (if s then Y else X) a b) :
      G.edist (s,a) (s,b) ≤ 1 := by
    apply G.edist_le_one_iff_adj_or_eq.mpr
    by_cases e : a = b
    · exact Or.inr (e ▸ rfl)
    · exact Or.inl ⟨fun eq => e (congrArg Prod.snd eq), by simpa using h⟩
  have twin (s : Bool) (a : Spot n) : G.edist (s,a) (!s,a) ≤ 1 := by
    apply G.edist_le_one_iff_adj_or_eq.mpr; left; cases s <;> simp [G,diameterGadget]
  have hub (s : Bool) (a b : Spot n) : G.edist (s,a) (s,b) ≤ 2 :=
    (G.edist_triangle (v := (s,none))).trans (add_le_add (near s a none (by cases a <;> trivial))
      (near s none b (by trivial)))
  have global : G.ediam ≤ 3 := by
    apply G.ediam_le_of_edist_le; rintro ⟨s,a⟩ ⟨t,b⟩
    by_cases h : t = s
    · subst t; exact (hub s a b).trans (by decide)
    · have e : t = !s := by cases t <;> cases s <;> simp_all
      subst t; exact (G.edist_triangle (v := (s,b))).trans (add_le_add (hub s a b) (twin s b))
  change G.ediam = _
  split_ifs with dis
  · apply le_antisymm
    · apply G.ediam_le_of_edist_le; rintro ⟨s,a⟩ ⟨t,b⟩
      by_cases h : t = s
      · subst t; exact hub s a b
      · have e : t = !s := by cases t <;> cases s <;> simp_all
        subst t
        have alt : localLink (if s then Y else X) a b ∨ localLink (if !s then Y else X) a b := by
          have no (i j : Fin n) : (i,j) ∉ X ∨ (i,j) ∉ Y := by
            by_cases h : (i,j) ∈ X
            · exact Or.inr (disjoint_left.mp dis h)
            · exact Or.inl h
          rcases a with _ | ⟨u,i⟩ <;> rcases b with _ | ⟨v,j⟩ <;> try exact Or.inl trivial
          cases s <;> cases u <;> cases v <;>
            first | exact Or.inl trivial | exact no .. | exact (no ..).symm
        rcases alt with h | h
        · exact (G.edist_triangle (v := (s,b))).trans (add_le_add (near s a b h) (twin s b))
        · exact (G.edist_triangle (v := (!s,a))).trans (add_le_add (twin s a) (near (!s) a b h))
    · let i : Fin n := ⟨0,hn⟩
      have far : 1 < G.edist (false,none) (true,some (true,i)) := by
        rw [lt_iff_not_ge, G.edist_le_one_iff_adj_or_eq]; simp [G,diameterGadget]
      exact (Order.add_one_le_of_lt far).trans G.edist_le_ediam
  · apply le_antisymm global
    obtain ⟨⟨i,j⟩,hx,hy⟩ := not_disjoint_iff.mp dis
    let a : Spot n := some (false,i)
    let b : Spot n := some (true,j)
    have far : 2 < G.edist (false,a) (true,b) := by
      apply G.two_lt_edist_iff.mpr
      refine ⟨by simp, by simp [G,diameterGadget,a,b], Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      rintro ⟨s,c⟩ h
      obtain ⟨h₁,h₂⟩ := G.mem_commonNeighbors.mp h
      cases s with
      | false =>
        have e : b = c := h₂.2
        subst c
        exact (show (i,j) ∉ X from h₁.2) hx
      | true =>
        have e : a = c := h₁.2
        subst c
        exact (show (i,j) ∉ Y from h₂.2) hy
    exact (Order.add_one_le_of_lt far).trans G.edist_le_ediam

end MathlibExt.Computability.CommunicationComplexity
