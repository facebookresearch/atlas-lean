/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TournamentFeedback
public import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Branch
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.FinRange

/-!
# Original-label obstructions and surviving order

Generate each triangle as its unordered three-vertex set, so its three choices of starting
vertex do not produce three constraints. On the surviving labels the arc relation is a
strict total order. Insert by original arcs to compute its topological listing.
-/

public section

namespace Cslib.Algorithms.Lean.TournamentFeedback

open Finset _root_.TournamentFeedback
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted

variable {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]

private def allTriangles (V : Finset (Fin n)) : List (Finset (Fin n)) :=
  let vs := V.sort (· ≤ ·)
  vs.flatMap fun a => vs.flatMap fun b => (vs.filter fun c => decide (R a b ∧ R b c ∧ R c a)).map
    fun c => {a,b,c}

/-- **Distinct triangle constraints.** Each directed triangle contributes its original
three labels in a canonical order, independent of its cyclic starting point. The labels
may be a proper subset of the ambient tournament.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop. 2.1, p.
3](https://arxiv.org/pdf/1511.01137v1#page=3), for the triangle family. The finite enumeration
and original-label representation are given here. -/
def clauses (V : Finset (Fin n)) : List (List (Fin n)) :=
  (allTriangles R V).dedup.map (fun S => S.sort (· ≤ ·))

private lemma in_family {V : Finset (Fin n)} {B : List (Fin n)} : B ∈ clauses R V ↔
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, Triangle R a b c ∧ B = ({a,b,c} : Finset _).sort (· ≤ ·) := by
  simp only [clauses,List.mem_map,List.mem_dedup,allTriangles,List.mem_flatMap,Finset.mem_sort,
    List.mem_filter,decide_eq_true_eq]; constructor
  · rintro ⟨S,⟨a,ha,b,hb,c,⟨hc,tri⟩,rfl⟩,rfl⟩; exact ⟨a,ha,b,hb,c,hc,tri,rfl⟩
  · rintro ⟨a,ha,b,hb,c,hc,tri,rfl⟩; exact ⟨_,⟨a,ha,b,hb,c,⟨hc,tri⟩,rfl⟩,rfl⟩

/-- **Every clause has exactly three distinct input labels.** In particular the bounded
search need never choose among more than three vertices at a branch.

Source: original directed triangles of M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[§2](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem clause_spec (t : IsTournament R) (V : Finset (Fin n)) {B} (m : B ∈ clauses R V) :
    B.Nodup ∧ B.length = 3 ∧ ∀ x ∈ B, x ∈ V := by
  obtain ⟨a,ha,b,hb,c,hc,⟨ab,bc,ca⟩,rfl⟩ := (in_family R).mp m
  have diff {x y : Fin n} (arc : R x y) : x ≠ y := fun e => t.1 y (e ▸ arc)
  refine ⟨sort_nodup ..,?_,?_⟩
  · simp [length_sort, card_insert_of_notMem, diff ab, diff bc, Ne.symm (diff ca)]
  · intro x hx; simp only [mem_sort,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-- **Hitting these finite clauses removes all cycles.** The constraints neither lose
any triangle nor introduce obstructions from outside the current vertex set.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop.
2.1](https://arxiv.org/pdf/1511.01137v1#page=3), instantiated here on the generated triangle
family. -/
theorem hits_iff (t : IsTournament R) (V D : Finset (Fin n)) :
    Hits (clauses R V) D ↔ AcyclicOn R (V \ D) := by
  rw [deletion_iff t]; constructor
  · intro h a ha b hb c hc tri
    obtain ⟨x,m,cut⟩ := h _ ((in_family R).mpr ⟨a,ha,b,hb,c,hc,tri,rfl⟩)
    simp only [mem_sort,mem_insert,mem_singleton] at m; rcases m with rfl | rfl | rfl <;> tauto
  · intro h B m; obtain ⟨a,ha,b,hb,c,hc,tri,rfl⟩ := (in_family R).mp m
    rcases h a ha b hb c hc tri with x | x | x
    · exact ⟨a,by simp,x⟩
    · exact ⟨b,by simp,x⟩
    · exact ⟨c,by simp,x⟩

private def place (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y::ys => if R x y then x::y::ys else y::place x ys

private lemma place_perm (x : Fin n) (ys : List (Fin n)) : (place R x ys).Perm (x::ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih => rw [place]; split
                    · exact .refl _
                    · exact (ih.cons y).trans (List.Perm.swap ..)

private lemma place_ok {V : Finset (Fin n)} (t : IsTournament R) (tr : IsTransitiveOn R V)
    {x : Fin n} (hx : x ∈ V) (ys : List (Fin n)) (sub : ∀ y ∈ ys, y ∈ V) (fresh : x ∉ ys)
    (ord : ys.Pairwise R) : (place R x ys).Pairwise R := by
  induction ys with
  | nil => simp [place]
  | cons y ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have neq : x ≠ y := fun e => fresh (e ▸ .head _)
    have small := fun z m => sub z (.tail _ m); have hy := sub y (.head _)
    rw [place]; split
    next before =>
      apply List.pairwise_cons.mpr; refine ⟨?_,ord⟩
      intro z m; rcases List.mem_cons.mp m with rfl | m
      · exact before
      · exact tr x hx y hy z (small z m) before (first z m)
    next after =>
      apply List.pairwise_cons.mpr; refine ⟨?_,ih small (fun m => fresh (.tail _ m)) tail⟩
      intro z m; rcases List.mem_cons.mp ((place_perm R x ys).mem_iff.mp m) with rfl | m
      · exact (t.2 y _ (Ne.symm neq)).mpr after
      · exact first z m

/-- **List the vertices in tournament order.** This is an executable certificate on an
acyclic induced subtournament; it does not use an oracle for deciding closed walks.

Source: topological order of a transitive tournament in M. Mnich, V. Vassilevska Williams and L.
A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1
(2015), [§2, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3); the insertion routine is given
here. -/
def ranking (V : Finset (Fin n)) : List (Fin n) := (V.sort (· ≤ ·)).foldr (place R) []

/-- **The ranking certifies all surviving arcs.** Every original vertex in the set occurs
exactly once. Between any earlier and later entries the arc points forward; in a tournament
this precludes a backward arc.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[§2](https://arxiv.org/pdf/1511.01137v1#page=3), for the equivalence with topological order; the
concrete original-label witness is verified here. -/
theorem ranking_spec (t : IsTournament R) (V : Finset (Fin n)) (ok : AcyclicOn R V) :
    (ranking R V).Perm (V.sort (· ≤ ·)) ∧ (ranking R V).Pairwise R := by
  have aux (l : List (Fin n)) (sub : ∀ x ∈ l, x ∈ V) (nd : l.Nodup) :
      (l.foldr (place R) []).Perm l ∧ (l.foldr (place R) []).Pairwise R := by
    induction l with
    | nil => exact ⟨.refl _,by simp⟩
    | cons x l ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨perm,pw⟩ := ih (fun z m => sub z (.tail _ m)) tail
      exact ⟨(place_perm R x _).trans (perm.cons x),place_ok R t ((acyclic_iff t V).mp ok)
        (sub x (.head _)) _ (fun y m => sub y (.tail _ (perm.mem_iff.mp m)))
        (fun m => fresh (perm.mem_iff.mp m)) pw⟩
  exact aux _ (fun x m => (mem_sort ..).mp m) (sort_nodup ..)

end Cslib.Algorithms.Lean.TournamentFeedback
