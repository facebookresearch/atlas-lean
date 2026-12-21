/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsDefs

/-!
# The tournament feedback-vertex decision threshold

Keep the directed instance's original `Fin n` vertices and listed arcs. The existing
decision predicate tests every closed walk of *positive* length, including walks with
repeated vertices. It is true exactly at budgets covering the computed minimum when the
input is a tournament. The separate well-formed bitstring convention excludes budget zero.
-/

public section

namespace Cslib.Algorithms.Lean.TournamentFeedback

open Finset _root_.TournamentFeedback
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
namespace Decision

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted (IsTournament)

private abbrev ModelTournament :=
  MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments.IsTournament

private def arc (i : FeedbackVertexSetDirectedInstance) (a b : Fin i.1) := (a.val,b.val) ∈ i.2.1
private instance arcDec (i : FeedbackVertexSetDirectedInstance) : DecidableRel (arc i) :=
  fun a b => inferInstanceAs (Decidable ((a.val,b.val) ∈ i.2.1))

private lemma tournament {i : FeedbackVertexSetDirectedInstance} (simple : SimpleArcs i)
    (arcs : ModelTournament i) : IsTournament (arc i) := by
  refine ⟨fun x e => (simple.2 (x.val,x.val) e).2.2 rfl,?_⟩
  intro x y diff; exact arcs x x.isLt y y.isLt (fun h => diff (Fin.ext h))

/-- **Optimize a tournament arc list on its original vertices.** The budget field is
not consulted by the optimizer. On a simple tournament the result consists of a minimum
deletion and a permutation of all surviving labels in forward-arc order.

Source: feedback and topological-order characterization in M. Mnich, V. Vassilevska Williams and
L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1
(2015), [§2, Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3); this is the
directed-instance adapter. -/
def optimize (i : FeedbackVertexSetDirectedInstance) : Finset (Fin i.1) × List (Fin i.1) :=
  solve (arc i) univ

private theorem all_walks (i : FeedbackVertexSetDirectedInstance) (S : Finset (Fin i.1)) :
    AcyclicOn (arc i) (univ \ S) ↔ ∀ m (f : Fin (m+2) → Fin i.1),
      SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ S := by
  classical
  unfold AcyclicOn; simp only [mem_sdiff,mem_univ,true_and,not_forall,not_not]; rfl

/-- **Exact threshold for the existing directed feedback-vertex predicate.** On a simple
tournament, `FeedbackVertexSetDirectedFeasible` holds exactly when its budget is at least
the returned deletion count. This equivalence also works at budget zero; positivity of the
encoded decision instance's budget is a separate convention, not a graph hypothesis.

Source: M. Mnich, V. Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback
Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop. 2.1, p.
3](https://arxiv.org/pdf/1511.01137v1#page=3), for triangle transversals. The equivalence with
the existing positive-length walk predicate is proved here. -/
theorem feasible_iff (i : FeedbackVertexSetDirectedInstance) (simple : SimpleArcs i)
    (arcs : MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments.IsTournament i) :
    FeedbackVertexSetDirectedFeasible i ↔ (optimize i).1.card ≤ i.2.2 := by
  obtain ⟨_,ac,_,_,best⟩ := solve_spec (arc i) (tournament simple arcs) univ
  constructor
  · rintro ⟨X,small,hits⟩; exact (best.2 ⟨X,subset_univ _,(all_walks i X).mpr hits,rfl⟩).trans small
  · intro room; exact ⟨_,room,(all_walks i _).mp ac⟩

/-- **Surviving order and forbidden-walk certificate for the directed instance.** The
returned deletion hits every positive-length closed directed walk. The reported order
covers exactly the complement and has all original arcs forward. No reversal of an arc is allowed.

Source: topological order in M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[§2](https://arxiv.org/pdf/1511.01137v1#page=3); this original-index certificate is verified
here. -/
theorem optimize_spec (i : FeedbackVertexSetDirectedInstance) (simple : SimpleArcs i)
    (arcs : MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments.IsTournament i) :
    let z := optimize i
    z.2.Perm ((univ \ z.1).sort (· ≤ ·)) ∧ z.2.Pairwise (Arc i) ∧
      ∀ m (f : Fin (m+2) → Fin i.1), SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ z.1 := by
  obtain ⟨_,ac,ord,pw,_⟩ := solve_spec (arc i) (tournament simple arcs) univ
  exact ⟨ord,pw,(all_walks i _).mp ac⟩

private def graphOK (i : FeedbackVertexSetDirectedInstance) : Bool := decide
  (i.2.1.Nodup ∧ (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
    ∀ a b : Fin i.1, a ≠ b → (arc i a b ↔ ¬ arc i b a))

private theorem graphOK_iff (i : FeedbackVertexSetDirectedInstance) : graphOK i = true ↔
    SimpleArcs i ∧ ModelTournament i := by
  rw [graphOK,decide_eq_true_eq]; constructor
  · rintro ⟨nd,valid,orient⟩; refine ⟨⟨nd,valid⟩,?_⟩; intro u hu v hv neq
    exact orient ⟨u,hu⟩ ⟨v,hv⟩ (fun h => neq (congrArg Fin.val h))
  · rintro ⟨⟨nd,valid⟩,arcs⟩; exact ⟨nd,valid,fun a b ne => arcs a a.isLt b b.isLt
      (fun h => ne (Fin.ext h))⟩

/-- **Validate arc endpoints, simplicity and the tournament property before solving.**
An invalid digraph returns `none`. A valid transitive tournament, including the empty
tournament, returns `some` with no deletions. This optimizer does not reject a zero budget.

Source: simple tournaments as in M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[§2](https://arxiv.org/pdf/1511.01137v1#page=3). The validation mirrors the graph part of the
existing directed instance. -/
def checked (i : FeedbackVertexSetDirectedInstance) : Option (Finset (Fin i.1) × List (Fin i.1)) :=
  if graphOK i then some (optimize i) else none

/-- **Well-formed decision threshold, including the original budget convention.** A
qualifying checked result and `0 < K ≤ n` are together equivalent to the original
well-formedness and directed feedback-vertex feasibility for this tournament instance.

Source: verified here from the triangle criterion in M. Mnich, V. Vassilevska Williams and L. A.
Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3), against the original instance. -/
theorem checked_threshold (i : FeedbackVertexSetDirectedInstance) :
    ((0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ ∃ z, checked i = some z ∧ z.1.card ≤ i.2.2) ↔
      MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments.WellFormed i ∧
      FeedbackVertexSetDirectedFeasible i := by
  constructor
  · rintro ⟨lim,z,ret,small⟩; unfold checked at ret; split at ret
    next ok =>
      obtain rfl := Option.some.inj ret; obtain ⟨a,b⟩ := (graphOK_iff i).mp ok
      exact ⟨⟨a,b,lim⟩,(feasible_iff i a b).mpr small⟩
    next _ => cases ret
  · rintro ⟨⟨simple,arcs,lim⟩,yes⟩; have ok := (graphOK_iff i).mpr ⟨simple,arcs⟩
    exact ⟨lim,_,by simp [checked,ok],(feasible_iff i simple arcs).mp yes⟩


/-- **Decide a supplied deletion budget without computing the minimum first.** On a
valid tournament branch directly to depth `K`. If the budget suffices, return a deletion
within it and the surviving order. Unlike `optimize`, this routine need not minimize the
size of a successful witness. Invalid graph input never returns a certificate.

Source: search derived here from the three-vertex obstructions of M. Mnich, V. Vassilevska
Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*,
arXiv:1511.01137v1 (2015), [Prop. 2.1, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3). -/
def withinBudget (i : FeedbackVertexSetDirectedInstance) :
    Option (Finset (Fin i.1) × List (Fin i.1)) :=
  if graphOK i then (bounded i.2.2 (clauses (arc i) univ)).map (fun D =>
    (D,ranking (arc i) (univ \ D))) else none

/-- **Bounded search agrees exactly with directed feedback feasibility.** This statement
validates graph data and then uses the original directed predicate, with no promise that
the minimum is known to the caller. In particular a zero budget tests acyclicity.

Source: verified here for the triangle criterion in M. Mnich, V. Vassilevska Williams and L. A.
Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem withinBudget_iff (i : FeedbackVertexSetDirectedInstance) :
    (withinBudget i).isSome ↔ (SimpleArcs i ∧
      MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments.IsTournament i) ∧
        FeedbackVertexSetDirectedFeasible i := by
  unfold withinBudget; split
  next valid =>
    obtain ⟨s,t⟩ := (graphOK_iff i).mp valid
    simp only [Option.isSome_map,budget_iff _ (tournament s t)]
    exact ⟨fun ok => ⟨⟨s,t⟩,(feasible_iff i s t).mpr ok⟩,fun h => (feasible_iff i s t).mp h.2⟩
  next invalid =>
    constructor
    · intro bad; cases bad
    · intro h; exact (invalid ((graphOK_iff i).mpr h.1)).elim

/-- **Sound original-label certificate for a successful bounded search.** The output
uses at most the specified number of deletions and hits every positive-length closed walk.
It lists every survivor, so the direction of each surviving arc can be checked by its indices.

Source: the topological-order interpretation of M. Mnich, V. Vassilevska Williams and L. A.
Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[§2, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3), realized by the search certificate. -/
theorem withinBudget_sound (i : FeedbackVertexSetDirectedInstance) {D order}
    (ret : withinBudget i = some (D, order)) : D.card ≤ i.2.2 ∧
    (∀ m (f : Fin (m+2) → Fin i.1), SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ D) ∧
    order.Perm ((univ \ D).sort (· ≤ ·)) ∧ ∀ x ∈ order, ∀ y ∈ order,
      Arc i x y ↔ order.idxOf x < order.idxOf y := by
  unfold withinBudget at ret; split at ret
  next valid =>
    obtain ⟨s,t⟩ := (graphOK_iff i).mp valid; have tour := tournament s t
    obtain ⟨X,ok,e⟩ := Option.map_eq_some_iff.mp ret; cases e
    obtain ⟨small,hit,_⟩ := bounded_sound _ _ ok; have ac := (hits_iff _ tour _ _).mp hit
    obtain ⟨perm,pw⟩ := ranking_spec _ tour _ ac
    exact ⟨small,(all_walks i _).mp ac,perm,fun _ hx _ hy => arc_iff_idxOf tour pw hx hy⟩
  next _ => cases ret

end Decision
end Cslib.Algorithms.Lean.TournamentFeedback
