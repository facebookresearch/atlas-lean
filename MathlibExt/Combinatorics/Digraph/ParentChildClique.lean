/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The clique family for parent-child consensus

Aguse, Qi and El-Kebir, *Summarizing the solution space in tumor phylogeny inference by multiple
consensus trees*, §3.2 and Supplement A.1.2, <https://doi.org/10.1093/bioinformatics/btz312>.
One tree for each vertex, on the same distinctly tagged root, extra label, vertices and edges.
-/

@[expose] public section

namespace ParentChildConsensus

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

/-- Two distinguished labels, one label per graph vertex and one per undirected edge. -/
abbrev GadgetLabel := Option (Option (Fin n ⊕ ↥H.edgeFinset))

/-- In the tree indexed by `i`, the root parents the extra label and all vertices. The parent of
an edge label is the extra label if the edge is incident to `i`, and vertex `i` otherwise. -/
def gadgetTree (i : Fin n) : Tree (GadgetLabel H) :=
  let p : GadgetLabel H → GadgetLabel H
    | some (some (.inr e)) => if i ∈ e.val then some none else some (some (.inl i))
    | _ => none
  let level : GadgetLabel H → ℕ
    | none => 0
    | some (some (.inr _)) => 2
    | _ => 1
  ofParent none p level (by
    rintro (_ | (_ | (v | e))) hv
    · exact (hv rfl).elim
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
    · change level (if i ∈ e.val then _ else _) < 2
      split <;> exact Nat.lt_succ_self 1)

/-- Common labels and incidence are realized by the gadget, not auxiliary hypotheses: the extra
label is the parent of an edge label precisely at the two endpoint-indexed trees. -/
theorem extra_parent_iff (i : Fin n) (e : ↥H.edgeFinset) :
    ((some none, some (some (.inr e))) : GadgetLabel H × GadgetLabel H) ∈ (gadgetTree H i).1 ↔
      i ∈ e.val := by
  classical
  simp [gadgetTree, ofParent]

/-- The cost threshold in Lemmas 5–6. Integer subtraction preserves negative thresholds for
sparse graphs, which cannot equal a feasible cost. -/
def cliqueThreshold (c : ℕ) : ℤ := 2 * (((c : ℤ) - 1) * H.edgeFinset.card - c.choose 2)

end ParentChildConsensus
