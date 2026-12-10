/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.Data.Finset.Lattice.Fold

/-! # The least layering of a finite directed acyclic graph -/

@[expose] public section

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- **Tight vertex layers.** A natural-number assignment is tight if it increases on edges
and each positive label is one more than the label of some immediate predecessor. In
particular every source has label zero. Different vertices may share a label.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 1.26, p. 74, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, for finite DAGs;
the predicate itself makes sense on any digraph. -/
def IsTightLayering (G : Digraph V) (f : V → ℕ) : Prop :=
  (∀ ⦃u v⦄, G.Adj u v → f u < f v) ∧
    ∀ v, f v = 0 ∨ ∃ u, G.Adj u v ∧ f v = f u + 1

/-- **Pointwise least layers.** If $f$ is tight and $g$ increases on edges, then $f(v)\le g(v)$
at every vertex $v$. This comparison requires neither an upper bound on the labels nor a
chosen ordering of the vertices.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 1.26 and its proof, pp. 74–75, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The comparison with arbitrary feasible labels, on any vertex type, is proved here. -/
theorem IsTightLayering.le {f g : V → ℕ} (hf : G.IsTightLayering f)
    (hg : ∀ ⦃u v⦄, G.Adj u v → g u < g v) : f ≤ g := by
  intro v
  apply (measure f).wf.induction v
  intro x ih
  rcases hf.2 x with hz | ⟨u, hu, hs⟩
  · rw [hz]; exact Nat.zero_le _
  · have hle : f u ≤ g u := ih u (hf.1 hu)
    exact hs ▸ Nat.succ_le_of_lt (hle.trans_lt (hg hu))

private noncomputable def height [Fintype V] [DecidableRel G.Adj] (ha : G.IsAcyclic) : V → ℕ :=
  (isAcyclic_iff_wellFounded.mp ha).fix fun v rec =>
    (G.parentsOf v).attach.sup fun u => rec u.val (mem_parentsOf.mp u.property) + 1

private theorem height_eq [Fintype V] [DecidableRel G.Adj] (ha : G.IsAcyclic) (v : V) :
    height ha v = (G.parentsOf v).sup (fun u => height ha u + 1) := by
  rw [height, WellFounded.fix_eq]
  change (G.parentsOf v).attach.sup (fun u => height ha u.val + 1) = _
  apply le_antisymm
  · exact Finset.sup_le fun u _ => Finset.le_sup (f := fun x => height ha x + 1) u.property
  · exact Finset.sup_le fun u hu => Finset.le_sup
      (f := fun x : ↥(G.parentsOf v) => height ha x.val + 1)
      (b := ⟨u, hu⟩) (Finset.mem_attach ..)

/-- **A finite DAG has one tight layering.** On a finite directed acyclic graph there exists
exactly one natural label assignment that is strict along edges and tight at each vertex.
It gives the pointwise least possible labels, not a unique topological order.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 1.26, pp. 74–75, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, for the
uniqueness assertion. Existence for this formulation is included here. -/
theorem IsAcyclic.existsUnique_tightLayering [Finite V] (ha : G.IsAcyclic) :
    ∃! f : V → ℕ, G.IsTightLayering f := by
  classical
  let _ := Fintype.ofFinite V
  have tight : G.IsTightLayering (height ha) := by
    constructor
    · intro u v e
      rw [height_eq ha v]
      exact Nat.lt_of_succ_le (Finset.le_sup (f := fun x => height ha x + 1) (mem_parentsOf.mpr e))
    · intro v
      rw [height_eq ha v]
      by_cases he : (G.parentsOf v).Nonempty
      · obtain ⟨u, hu, hm⟩ := Finset.exists_mem_eq_sup (G.parentsOf v) he (fun x => height ha x + 1)
        exact Or.inr ⟨u, mem_parentsOf.mp hu, hm⟩
      · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  exact ⟨_, tight, fun f hf => le_antisymm (hf.le tight.1) (tight.le hf.1)⟩

end Digraph
