/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Overlap
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic

/-!
# Normal subgroups and the abelian extension with its prescribed basis
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.OpenSubgroupExtension

/-- **For a normal subgroup only continuity of the ambient conjugations needs testing.**
A group topology prescribed on a normal subgroup extends with that subgroup open exactly when
all the conjugations by ambient elements act continuously on the subgroup in its given topology.
The inverse of each action then acts continuously as well.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
-/
theorem normal_iff {G : Type*} [Group G] (H : Subgroup G) [H.Normal] [t : TopologicalSpace H]
    [IsTopologicalGroup H] : (∃ T, Extends H.subtype T) ↔
      ∀ g : G, Continuous (MulAut.conjNormal (H := H) g) := by
  constructor
  · rintro ⟨T,e⟩ g
    let _ := T.toTopologicalSpace; have : IsTopologicalGroup G := T.toIsTopologicalGroup
    have emb : IsOpenEmbedding H.subtype := e
    apply emb.isInducing.continuous_iff.mpr
    exact (IsTopologicalGroup.continuous_conj g).comp emb.continuous
  · intro h; apply (exists_iff H.subtype Subtype.val_injective).mpr
    intro g; rw [tendsto_map'_iff]
    have v := (h g).continuousAt (x := 1)
    have m : Tendsto (MulAut.conjNormal (H := H) g) (𝓝 1) (𝓝 1) := by simpa [ContinuousAt] using v
    exact (tendsto_map (f := H.subtype)).comp m

/-- **A subgroup of an abelian group extends its group topology with the same identity basis.**
For any group topology on a subgroup of an abelian group, the ambient group admits a unique
group topology making the subgroup inclusion an open embedding. The images of the members of
any prescribed identity-neighborhood basis form an identity-neighborhood basis there.

Source: The abelian existence and basis statement is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
Uniqueness is derived here. -/
theorem abelian_basis {G : Type*} [CommGroup G] (H : Subgroup G) [t : TopologicalSpace H]
    [IsTopologicalGroup H] {ι : Type*} {p : ι → Prop} {U : ι → Set H} (b : (𝓝 1).HasBasis p U) :
    ∃! T : GroupTopology G, Extends H.subtype T ∧
      (@nhds G T.toTopologicalSpace 1).HasBasis p (fun j => H.subtype '' U j) := by
  have c : Compatible H.subtype := by
    intro g; rw [show (fun x : G => g*x*g⁻¹) = id from funext (fun x => by simp [mul_comm g])]
    exact tendsto_id
  obtain ⟨T,e⟩ := (exists_iff H.subtype Subtype.val_injective).mpr c
  refine ⟨T,⟨e,?_⟩,fun _ h => unique_extension H.subtype h.1 e⟩
  rw [forced H.subtype T e,identity_filter H.subtype Subtype.val_injective]; exact b.map _

end Topology.OpenSubgroupExtension
