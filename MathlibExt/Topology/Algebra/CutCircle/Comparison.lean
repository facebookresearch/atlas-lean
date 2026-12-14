/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Incoming
public import MathlibExt.Topology.Algebra.CutCircle.Operations
import Mathlib.Tactic

/-!
# The cut strictly separates the usual and discrete group topologies
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

lemma cut_bounds : (⊥ : TopologicalSpace UnitAddCircle) < cut ∧
    cut < (inferInstance : TopologicalSpace UnitAddCircle) := by
  have nd : cut ≠ ⊥ := by
    intro h; apply cut_not_group; rw [h]; let : TopologicalSpace UnitAddCircle := ⊥
    have : DiscreteTopology UnitAddCircle := ⟨rfl⟩; infer_instance
  have nu : cut ≠ (inferInstance : TopologicalSpace UnitAddCircle) := fun eq =>
    cut_not_group (eq.symm ▸ (inferInstance : IsTopologicalAddGroup UnitAddCircle))
  exact ⟨bot_lt_iff_ne_bot.mpr nd, lt_of_le_of_ne (continuous_id_iff_le.mp standard_le) nu⟩

/-- **A connected topological group has no nonzero continuous additive map into the cut circle.**
Use the ordinary half-open topology for the circle target. An additive homomorphism from a
preconnected topological additive group is continuous into that target exactly when it is
zero. This does not assert the same for the usual compact circle target.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem connected_incoming {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [PreconnectedSpace G] (f : G →+ UnitAddCircle) : Continuous[_, cut] f ↔ f = 0 := by
  constructor
  · intro c; have op := (incoming f).1.mp c
    have cl : IsClopen (f.ker : Set G) := ⟨f.ker.isClosed_of_isOpen op, op⟩
    have all := cl.eq_univ ⟨0, f.ker.zero_mem⟩
    apply AddMonoidHom.ext; intro x; change x ∈ (f.ker : Set G); rw [all]; trivial
  · rintro rfl; let := cut; exact continuous_const

end Topology.CutCircle
