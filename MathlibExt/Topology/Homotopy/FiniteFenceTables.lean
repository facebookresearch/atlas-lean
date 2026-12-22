/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.AdmissibleFences
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import MathlibExt.Combinatorics.SimpleGraph.Connectivity
public import Mathlib.Data.Fintype.Pi

/-!
# A finite test for relative homotopy of maps of preorders

## References

* J. A. Barmak and E. G. Minian,
  [*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
  Proposition 4.1, p. 10.
-/

public section

open Set SimpleGraph Topology

namespace ContinuousMap.Fence

variable {X Y : Type*} [Preorder X] [Preorder Y]

/-- **Tables of monotone maps extending prescribed values.**
A table assigns one target value to each source point, preserves the preorder, and agrees
with prescribed data on all marked points. The prescribed data outside the marked set
have no effect and need not be monotone.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for the fixed restriction on a fence of order-preserving maps.
The table presentation and independent prescribed data are used here. -/
abbrev Table (A : Finset X) (b : X → Y) :=
  {h : X → Y // Monotone h ∧ ∀ x ∈ A, h x = b x}

variable {A : Finset X} {b : X → Y}

/-- **Comparison graph of monotone tables with fixed marked values.**
Its vertices are exactly the monotone assignments realizing the marked data. Two different
tables are adjacent if one is pointwise below the other; the direction of comparison
cannot be chosen independently in different rows.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for the relative fence criterion. This graph records the permitted
single comparisons. -/
abbrev tableGraph (A : Finset X) (b : X → Y) : SimpleGraph (Table A b) :=
  SimpleGraph.fromRel (· ≤ ·)

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [Topology.IsLowerSet X] [Topology.IsLowerSet Y]

-- A monotone table is a continuous map for the lower-set topologies.
def Table.toMap (t : Table A b) : C(X, Y) := ⟨t.val, IsLowerSet.monotone_iff_continuous.mp t.2.1⟩

@[simp] lemma Table.toMap_apply (t : Table A b) (x : X) : t.toMap x = t.val x := by rfl

/-- **Relative homotopy for lower-set topologies is table-graph reachability.**
For a finite source preorder and the lower-set topologies, two monotone tables satisfying
the marked values represent relatively homotopic maps precisely when a walk connects them
through tables with the same prescribed values. The target preorder need not be finite.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for finite spaces; the graph formulation on preorders with
possibly infinite target is derived here. -/
theorem table_homotopicRel_iff [Finite X] (f g : Table A b) :
    f.toMap.HomotopicRel g.toMap (A : Set X) ↔ (tableGraph A b).Reachable f g := by
  let u : Table A b → C(X, Y) := Table.toMap
  have groups : graph u = tableGraph A b := by
    apply congrArg SimpleGraph.fromRel; funext i j; apply propext
    exact forall_congr' (fun x => (IsLowerSet.specializes_iff_le (a := u i x) (b := u j x)))
  have pred : (fun k => k ∈ range u) = fun k : C(X, Y) => ∀ x ∈ (A : Set X), k x = f.toMap x := by
    funext k; apply propext; constructor
    · rintro ⟨t, rfl⟩ x hx; exact (t.2.2 x hx).trans (f.2.2 x hx).symm
    · intro h; exact ⟨⟨k, IsLowerSet.monotone_iff_continuous.mpr k.continuous,
        fun x hx => (h x hx).trans (f.2.2 x hx)⟩, DFunLike.ext _ _ (fun _ => rfl)⟩
  have hr := homotopicWith_iff_reachable u f g; rw [pred, groups] at hr; exact hr

end Topology

section Decision

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [DecidableLE X] [DecidableLE Y]

/-- **A decision test for marked homotopy of finite preorder tables.**
Equip the finite source and target preorders with their lower-set topologies. Breadth-first
search in the comparison graph of monotone tables satisfying the marked values decides
relative homotopy without enumerating functions of a real time parameter.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for the fence criterion. The finite decision test is derived here. -/
@[expose] def checkRel (f g : Table A b) : Bool := decide (g ∈ (tableGraph A b).reachableFinset f)

variable [TopologicalSpace X] [TopologicalSpace Y] [Topology.IsLowerSet X] [Topology.IsLowerSet Y]

/-- **The finite table test decides precisely relative homotopy.**
For lower-set topologies on finite preorders the table reachability test returns true if
and only if there is a continuous homotopy fixing the prescribed values on the marked set.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10. Correctness of the finite test is derived from the fence criterion. -/
theorem checkRel_eq_true (f g : Table A b) :
    checkRel f g = true ↔ f.toMap.HomotopicRel g.toMap (A : Set X) := by
  rw [checkRel, decide_eq_true_eq, mem_reachableFinset, table_homotopicRel_iff]

/-- **A simple comparison path is shorter than the number of admissible tables.**
For finite preorders with their lower-set topologies, a relative homotopy exists exactly
when the comparison graph has a path between the endpoint tables. It can be chosen without
repeated vertices and with strictly fewer edges than the number
of monotone tables with the prescribed values, including when the two endpoints coincide.
This counts graph edges, without inserting repetitions to prescribe the first direction.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 4.1, p. 10, for the unrestricted length of the finite fence. The simple-path
bound is derived here. -/
theorem table_homotopicRel_iff_short (f g : Table A b) :
    f.toMap.HomotopicRel g.toMap (A : Set X) ↔
      ∃ p : (tableGraph A b).Walk f g, p.IsPath ∧ p.length < Fintype.card (Table A b) := by
  rw [table_homotopicRel_iff]; constructor
  · intro hr; exact hr.elim_path (fun p => ⟨p.val, p.isPath, p.isPath.length_lt⟩)
  · rintro ⟨p, _, _⟩; exact p.reachable

end Decision
end ContinuousMap.Fence
