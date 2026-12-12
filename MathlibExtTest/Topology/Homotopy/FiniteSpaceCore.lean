/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FiniteSpaceCore
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Homotopy.Contractible

/-! # Different embedded cores, protected points, and an obstruction to marking duplicates -/

open Set Topology Topology.FiniteCore ContinuousMap

namespace FiniteCoreTest

private inductive Vertex | west | east | north | south | tip
  deriving DecidableEq

open Vertex

private instance vertexFintype : Fintype Vertex :=
  ⟨{west, east, north, south, tip}, fun x => by cases x <;> simp⟩

-- West and east are below both north and south, with one extra point above north.
private def below (a b : Vertex) : Bool :=
  a == b || ((a == west || a == east) && (b == north || b == south || b == tip)) ||
    (a == north && b == tip)

private instance vertexOrder : PartialOrder Vertex where
  le a b := below a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
private instance vertexDecidableLE : DecidableLE Vertex := fun a b =>
  inferInstanceAs (Decidable (below a b = true))
private instance vertexTopology : TopologicalSpace Vertex := Topology.lowerSet Vertex
private instance vertexLower : Topology.IsLowerSet Vertex := ⟨rfl⟩
private instance vertexT0 : T0Space Vertex where
  t0 := fun {_ _} h => le_antisymm (Topology.IsLowerSet.specializes_iff_le.mp h.specializes)
    (Topology.IsLowerSet.specializes_iff_le.mp h.specializes')

private abbrev withoutTip : Set Vertex := {tip}ᶜ
private abbrev withoutNorth : Set Vertex := {north}ᶜ
private abbrev marks : Set Vertex := {z | z ≠ tip ∧ z ≠ north}

private lemma beats : UpBeat north ∧ DownBeat tip := by
  simp only [UpBeat, DownBeat, Topology.IsLowerSet.specializes_iff_le]; decide

private lemma minimal_tip : MinimalRel (∅ : Set withoutTip) := by
  refine ⟨inferInstance, ?_⟩
  simp only [UpBeat, DownBeat, subtype_specializes_iff, Topology.IsLowerSet.specializes_iff_le]
  decide

private lemma minimal_north : MinimalRel (∅ : Set withoutNorth) := by
  refine ⟨inferInstance, ?_⟩
  simp only [UpBeat, DownBeat, subtype_specializes_iff, Topology.IsLowerSet.specializes_iff_le]
  decide

private lemma core_tip : IsCoreRel marks withoutTip :=
  ⟨fun _ h => h.1, ⟨inferInstance, fun z h => (minimal_tip.mem_of_beat z h).elim⟩,
    delete_beat (Or.inr beats.2)⟩

private lemma core_north : IsCoreRel marks withoutNorth :=
  ⟨fun _ h => h.2, ⟨inferInstance, fun z h => (minimal_north.mem_of_beat z h).elim⟩,
    delete_beat (Or.inl beats.1)⟩

-- The two deletion choices leave different subsets. Any comparison fixing the three
-- common marks must send the remaining north vertex to the remaining tip vertex.
example : withoutTip ≠ withoutNorth ∧ ∃ e : withoutTip ≃ₜ withoutNorth,
    (∀ z : withoutTip, z.val ∈ marks → (e z).val = z.val) ∧
      (e ⟨north, by decide⟩).val = tip := by
  have keep : north ∈ withoutTip := by decide
  refine ⟨fun he => (show north ∉ withoutNorth by decide) (he ▸ keep), ?_⟩
  obtain ⟨e, he⟩ := core_tip.homeomorph_fixing core_north
  refine ⟨e, he, ?_⟩
  let n : withoutTip := ⟨north, by decide⟩
  by_contra h
  change (e n).val ≠ tip at h
  have hz : (e n).val ∈ marks := ⟨h, (e n).property⟩
  let z : withoutTip := ⟨(e n).val, h⟩
  have ez : e z = e n := Subtype.ext (he z hz)
  exact hz.2 (congrArg Subtype.val (e.injective ez))

-- The four-point core is path connected but cannot contract to a point. Comparable
-- vertices give paths, whereas rigidity would force a constant map to equal the identity.
example : PathConnectedSpace withoutTip ∧ ¬ ContractibleSpace withoutTip := by
  let w : withoutTip := ⟨west, by decide⟩
  let e : withoutTip := ⟨east, by decide⟩
  let n : withoutTip := ⟨north, by decide⟩
  have edge (a b : withoutTip) (h : a.val ≤ b.val) : Joined a b := by
    have spec := (subtype_specializes_iff a b).mpr (Topology.IsLowerSet.specializes_iff_le.mpr h)
    exact (spec.joinedIn (Set.mem_univ a) (Set.mem_univ b)).joined
  have fromW (x : withoutTip) : Joined w x := by
    rcases x with ⟨v, hv⟩; cases v
    · exact Joined.refl _
    · exact (edge w n (by decide)).trans (edge e n (by decide)).symm
    · exact edge w _ (show west ≤ north by decide)
    · exact edge w _ (show west ≤ south by decide)
    · exact (hv rfl).elim
  refine ⟨⟨⟨w⟩, fun a b => (fromW a).symm.trans (fromW b)⟩, fun h => ?_⟩
  obtain ⟨q, H⟩ := id_nullhomotopic withoutTip
  have he := minimal_tip.eq_id_of_homotopicRel (homotopicRel_empty.mpr H.symm)
  have hw : q = w := DFunLike.congr_fun he w
  have hq : q = e := DFunLike.congr_fun he e
  exact (show w.val ≠ e.val by decide) (congrArg Subtype.val (hw.symm.trans hq))

-- The five-point space and its four-point core are homotopy equivalent but not
-- homeomorphic. The comparison of cores does not classify the original spaces up to homeomorphism.
example : Nonempty (Vertex ≃ₕ withoutTip) ∧ ¬ Nonempty (Vertex ≃ₜ withoutTip) := by
  refine ⟨⟨core_tip.inclusionEquiv.symm⟩, ?_⟩
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  have hlt := Fintype.card_subtype_lt (p := fun x : Vertex => x ∈ withoutTip)
    (x := tip) (by decide)
  exact (ne_of_lt hlt) h.symm

private inductive Twin | blue | red deriving DecidableEq
private instance twinFintype : Fintype Twin :=
  ⟨{Twin.blue, Twin.red}, fun x => by cases x <;> simp⟩
private instance twinTopology : TopologicalSpace Twin := ⊤
private instance twinIndiscrete : IndiscreteTopology Twin := ⟨rfl⟩

-- A prescribed representative in a non-T₀ space survives reduction. The two
-- indistinguishable points cannot both survive as distinct marks in any core.
example : IsCoreRel {Twin.red} {Twin.red} ∧ ¬ ∃ S, IsCoreRel (univ : Set Twin) S := by
  constructor
  · obtain ⟨S, hS⟩ := exists_core ({Twin.red} : Set Twin) (Set.subsingleton_singleton)
    have := hS.minimal.t0
    have hr : Twin.red ∈ S := hS.contains rfl
    have eq : S = {Twin.red} := by
      apply Subset.antisymm _ hS.contains
      intro x hx
      have hi : Inseparable (⟨x, hx⟩ : S) ⟨Twin.red, hr⟩ :=
        IsInducing.subtypeVal.inseparable_iff.mp (Inseparable.all x Twin.red)
      exact congrArg Subtype.val hi.eq
    exact eq ▸ hS
  · intro h
    have := (exists_coreRel_iff (univ : Set Twin)).mp h
    have hi : Inseparable (⟨Twin.blue, trivial⟩ : (univ : Set Twin)) ⟨Twin.red, trivial⟩ :=
      IsInducing.subtypeVal.inseparable_iff.mp (Inseparable.all _ _)
    exact (show Twin.blue ≠ Twin.red by decide) (congrArg Subtype.val hi.eq)

end FiniteCoreTest
