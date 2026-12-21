/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Packing

/-!
# Minimum feedback vertex set of a tournament

Return an optimal deletion set together with the surviving subtournament in forward-arc
order. The comparison is against arbitrary original vertex deletions hitting closed
walks, not only the algorithm's branches. A disjoint triangle packing supplies a valid
upper budget for iterative deepening without knowing the optimum.
-/

public section

namespace Cslib.Algorithms.Lean.TournamentFeedback

open Finset _root_.TournamentFeedback
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted

variable {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]

/-- **Minimum tournament feedback deletion and a surviving order.** Generate the
triangle family on the supplied vertex set, then search by increasing budget. The relation
must be a tournament for this to minimize feedback deletions: a directed four-cycle without
chords has no triangle to hit. Original labels are kept, and the empty input gives two empty
witnesses.

Source: the triangle reduction and the transitive remainder are M. Mnich, V. Vassilevska
Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*,
arXiv:1511.01137v1 (2015), [§2, Prop. 2.1, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3).
Exact branching is implemented here. -/
def solve (V : Finset (Fin n)) : Finset (Fin n) × List (Fin n) :=
  let L := clauses R V; let bound := (packing L).flatten.toFinset
  let D := (minimumUpTo L bound.card).getD bound
  (D,ranking R (V \ D))

/-- **Least cardinality against every feedback vertex set.** The returned subset leaves
no positive-length closed walk and achieves the smallest deletion size. The returned
order lists every survivor exactly once with every arc pointing forward. Different
optimal deletion sets may yield different orders.

Source: ordinary minimum feedback vertex set in M. Mnich, V. Vassilevska Williams and L. A.
Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[§1, p. 1 and Prop. 2.1, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3); the optimizer is
proved here. -/
theorem solve_spec (t : IsTournament R) (V : Finset (Fin n)) :
    let z := solve R V; let D := z.1; let l := z.2
    D ⊆ V ∧ AcyclicOn R (V \ D) ∧ l.Perm ((V \ D).sort (· ≤ ·)) ∧ l.Pairwise R ∧
    IsLeast {k | ∃ X ⊆ V, AcyclicOn R (V \ X) ∧ X.card = k} D.card := by
  let L := clauses R V; let B := (packing L).flatten.toFinset
  have three (C) (h : C ∈ L) := (clause_spec R t V h).2.1
  have p := packing_spec L three
  obtain ⟨legal,iff⟩ := minimumUpTo_spec L B.card
  obtain ⟨D,found⟩ := Option.isSome_iff_exists.mp (iff.mpr ⟨B,le_rfl,p.2.2.1⟩)
  obtain ⟨hit,_,best,orig⟩ := legal D found
  have sub : D ⊆ V := orig V (fun C m => (clause_spec R t V m).2.2)
  have ac := (hits_iff R t V D).mp hit; have order := ranking_spec R t _ ac
  have eq : solve R V = (D,ranking R (V \ D)) := by
    let f := fun X : Finset (Fin n) => (X,ranking R (V \ X))
    change f ((minimumUpTo L B.card).getD B) = f D; rw [found]; rfl
  rw [eq]; refine ⟨sub,ac,order.1,order.2,⟨_,sub,ac,rfl⟩,?_⟩
  rintro k ⟨X,_,hx,e⟩; exact (best X ((hits_iff R t V X).mpr hx)).trans_eq e

/-- **Largest transitive subtournament is the complement of the returned deletion.**
Its size plus the deletion count is the size of the original carrier. Every other
transitive subtournament on these labels has at most this many vertices.

Source: complementary formulations noted by M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [§2, p.
3](https://arxiv.org/pdf/1511.01137v1#page=3). This theorem concerns a supplied tournament, not
an extremal bound over all tournaments. -/
theorem largest_transitive (t : IsTournament R) (V : Finset (Fin n)) :
    let D := (solve R V).1
    (V \ D).card + D.card = V.card ∧ IsGreatest {k | ∃ U ⊆ V, IsTransitiveOn R U ∧ U.card = k}
      (V \ D).card := by
  obtain ⟨sub,ac,_,_,best⟩ := solve_spec R t V
  have balance := card_sdiff_add_card_eq_card sub
  exact ⟨balance,⟨_,sdiff_subset,(acyclic_iff t _).mp ac,rfl⟩,by
    rintro _ ⟨U,inside,tr,rfl⟩
    have eq : V \ (V \ U) = U := by ext x; simp only [mem_sdiff]; constructor <;> grind
    have alt : (solve R V).1.card ≤ (V \ U).card :=
      best.2 ⟨V \ U,sdiff_subset,by rw [eq]; exact (acyclic_iff t U).mpr tr,rfl⟩
    have len := card_sdiff_add_card_eq_card inside; omega⟩

/-- **Sharp budget test on a tournament subset.** A budgeted search succeeds precisely
at or above the true minimum, including budget zero. There is no quantification over
tournament completions or changes to arcs.

Source: verified here using M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop.
2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem budget_iff (t : IsTournament R) (V : Finset (Fin n)) (k : ℕ) :
    (bounded k (clauses R V)).isSome ↔ (solve R V).1.card ≤ k := by
  rw [bounded_iff]; obtain ⟨sub,ac,_,_,best⟩ := solve_spec R t V
  constructor
  · rintro ⟨D,small,hit⟩
    have trim : Hits (clauses R V) (D ∩ V) := by
      intro C m; obtain ⟨x,xc,xd⟩ := hit C m
      exact ⟨x,xc,mem_inter.mpr ⟨xd,(clause_spec R t V m).2.2 _ xc⟩⟩
    exact (best.2 ⟨D ∩ V,inter_subset_right,(hits_iff R t V _).mp trim,rfl⟩).trans
      ((card_le_card inter_subset_left).trans small)
  · intro ok; exact ⟨_,ok,(hits_iff R t V _).mpr ac⟩

/-- **A concrete bracket on the optimum.** The greedy packing of disjoint directed
triangles lower-bounds the optimal deletion count; its vertex union is a feasible upper
bound of size at most three times the number packed. The exact optimizer need not equal
that packing number.

Source: certificate derived here from M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop.
2.1](https://arxiv.org/pdf/1511.01137v1#page=3), not their approximation algorithm. -/
theorem packing_bounds (t : IsTournament R) (V : Finset (Fin n)) :
    let P := packing (clauses R V); let D := (solve R V).1
    P.length ≤ D.card ∧ D.card ≤ P.flatten.toFinset.card ∧ P.flatten.toFinset.card ≤ 3*P.length ∧
      AcyclicOn R (V \ P.flatten.toFinset) := by
  let L := clauses R V; let P := packing L
  obtain ⟨sub,_,hit,lower,size⟩ := packing_spec L (fun _ m => (clause_spec R t V m).2.1)
  have cover := (hits_iff R t V _).mp hit
  have inside : P.flatten.toFinset ⊆ V := by
    intro x m; obtain ⟨B,mb,hx⟩ := List.mem_flatten.mp (List.mem_toFinset.mp m)
    exact (clause_spec R t V (sub mb)).2.2 x hx
  obtain ⟨_,ac,_,_,best⟩ := solve_spec R t V
  exact ⟨lower _ ((hits_iff R t V _).mpr ac),best.2 ⟨_,inside,cover,rfl⟩,size,cover⟩

end Cslib.Algorithms.Lean.TournamentFeedback
