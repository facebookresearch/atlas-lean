/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TransitiveSubtournament
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Feedback vertex sets of tournaments are triangle transversals

Use the original arc relation on the surviving labels and the repository's finite-index
closed-walk predicate. A feedback set must hit a three-cycle. Conversely, without such
a triple the tournament relation is transitive, so even closed walks with repetitions
are impossible.
-/

public section

namespace TournamentFeedback

open Finset SimpleGraph
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted

variable {n : ℕ} {R : Fin n → Fin n → Prop}

/-- **Directed triangle in the original relation.** The last arc points back to the
first vertex. For a tournament these three vertices are necessarily distinct.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop. 2.1, p.
3](https://arxiv.org/pdf/1511.01137v1#page=3). -/
@[expose] def Triangle (R : Fin n → Fin n → Prop) (a b c : Fin n) := R a b ∧ R b c ∧ R c a

/-- **No positive-length closed walk in a surviving set.** This uses the original
`IsDirectedCycle`, which allows the walk to repeat vertices, not just simple cycles.

Source: feedback set and acyclic remainder in M. Mnich, V. Vassilevska Williams and L. A. Végh,
*A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [§2,
p. 3](https://arxiv.org/pdf/1511.01137v1#page=3). -/
@[expose] def AcyclicOn (R : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  ∀ m (f : Fin (m+2) → Fin n), IsDirectedCycle R m f → ¬ ∀ j, f j ∈ U

private theorem asymm (t : IsTournament R) {a b} (ab : R a b) : ¬R b a :=
  (t.2 a b (fun eq => t.1 b (eq ▸ ab))).mp ab

/-- **A transitive subtournament is exactly a triangle-free subtournament.** Completeness
forces the third arc of any two-step path unless the reverse arc closes a triangle.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop. 2.1, p.
3](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem transitive_iff (t : IsTournament R) (U : Finset (Fin n)) : IsTransitiveOn R U ↔
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ Triangle R a b c := by
  constructor
  · intro tr a ha b hb c hc tri; exact asymm t (tr a ha b hb c hc tri.1 tri.2.1) tri.2.2
  · intro no a ha b hb c hc ab bc
    have ne : a ≠ c := by rintro rfl; exact asymm t ab bc
    exact (t.2 a c ne).mpr fun ca => no a ha b hb c hc ⟨ab,bc,ca⟩

/-- **Absence of every closed walk is equivalent to transitivity on the remainder.**
In one direction a triangle gives the explicit walk `a,b,c,a`. In the other direction
transitivity propagates the first arc along a closed walk and would force a loop.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [§2 and Prop. 2.1, p.
3](https://arxiv.org/pdf/1511.01137v1#page=3); the connection to the finite-index walk
representation is proved here. -/
theorem acyclic_iff (t : IsTournament R) (U : Finset (Fin n)) :
    AcyclicOn R U ↔ IsTransitiveOn R U := by
  constructor
  · intro h; apply (transitive_iff t U).mpr; intro a ha b hb c hc tri
    let f : Fin 4 → Fin n := ![a,b,c,a]
    have cycle : IsDirectedCycle R 2 f := by
      refine ⟨rfl,?_⟩; intro i; fin_cases i
      · exact tri.1
      · exact tri.2.1
      · exact tri.2.2
    apply h 2 f cycle; intro j; fin_cases j <;> first | exact ha | exact hb | exact hc
  · intro tr m f cycle live
    have step (j : Fin (m+1)) : R (f 0) (f j.succ) := by
      induction j using Fin.induction with
      | zero => exact cycle.2 0
      | succ i ih => exact tr _ (live _) _ (live _) _ (live _) ih (cycle.2 i.succ)
    have bad := step (Fin.last m); rw [Fin.succ_last,← cycle.1] at bad; exact t.1 _ bad

/-- **Hit all triangles if and only if deleting the set hits all closed walks.** This
characterization works on any induced subset of the original tournament, not only on the
full carrier.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop.
2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem deletion_iff (t : IsTournament R) (V D : Finset (Fin n)) : AcyclicOn R (V \ D) ↔
    ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, Triangle R a b c → a ∈ D ∨ b ∈ D ∨ c ∈ D := by
  rw [acyclic_iff t,transitive_iff t]; constructor
  · intro none a ha b hb c hc tri; by_contra! miss
    exact none a (mem_sdiff.mpr ⟨ha,miss.1⟩) b (mem_sdiff.mpr ⟨hb,miss.2.1⟩) c
      (mem_sdiff.mpr ⟨hc,miss.2.2⟩) tri
  · intro hit a ha b hb c hc tri
    have h := hit a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1 tri
    simp only [mem_sdiff] at ha hb hc; tauto


/-- **Arc direction read from a topological certificate.** For two vertices occurring
in a forward-pairwise list, the original tournament has the arc from the first to the
second exactly when their indices occur in that order. This also excludes loops at a
listed vertex.

Source: topological ordering of a transitive tournament in M. Mnich, V. Vassilevska Williams and
L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1
(2015), [§2, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3); the rank equivalence is proved
here. -/
theorem arc_iff_idxOf (t : IsTournament R) {l : List (Fin n)} (fwd : l.Pairwise R)
    {a b} (ha : a ∈ l) (hb : b ∈ l) : R a b ↔ l.idxOf a < l.idxOf b := by
  have before {x y} (hx : x ∈ l) (hy : y ∈ l) (lt : l.idxOf x < l.idxOf y) : R x y := by
    have u := List.idxOf_lt_length_of_mem hx; have v := List.idxOf_lt_length_of_mem hy
    have h := List.pairwise_iff_getElem.mp fwd _ _ u v lt
    simpa only [List.getElem_idxOf u,List.getElem_idxOf v] using h
  refine ⟨?_,before ha hb⟩; intro ab
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with lt | eq | gt
  · exact lt
  · obtain rfl := (List.idxOf_inj ha).mp eq; exact (t.1 _ ab).elim
  · exact (asymm t ab (before hb ha gt)).elim

end TournamentFeedback
