/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Labels
public import MathlibExt.Topology.ChabautySpaceDisconnectedRealSubgroup
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Marking the closed integer subgroups
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted
local notation "S(" A ")" =>
  {H : Subgroup (Multiplicative A) // IsClosed (H : Set (Multiplicative A))}
attribute [local instance] chabautyTopology

section Subgroups
variable {A : Type} [AddGroup A] [TopologicalSpace A]

abbrev group (H : S(A)) : AddSubgroup A := AddSubgroup.toSubgroup.symm H.val
abbrev wrap (B : AddSubgroup A) (h : IsClosed (B : Set A)) : S(A) := ⟨AddSubgroup.toSubgroup B, h⟩
lemma ext_group {H K : S(A)} (e : group H = group K) : H = K :=
  Subtype.ext (AddSubgroup.toSubgroup.symm.injective e)

private lemma separation [LocallyCompactSpace A] (H J : S(A)) {x : A} (hx : x ∈ group H)
    (miss : x ∉ group J) : Disjoint (𝓝 H) (𝓝 J) := by
  obtain ⟨K, ck, inside, away⟩ := exists_compact_subset J.property.isOpen_compl miss
  let U : Set S(A) := {P | ((group P : Set A) ∩ interior K).Nonempty}
  let V : Set S(A) := {P | Disjoint (group P : Set A) K}
  have u : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem (.inr ⟨_, isOpen_interior, rfl⟩)
  have v : IsOpen V := TopologicalSpace.isOpen_generateFrom_of_mem (.inl ⟨K, ck, rfl⟩)
  refine Filter.disjoint_iff.mpr ⟨U, u.mem_nhds ⟨x, hx, inside⟩, V, v.mem_nhds
    (Set.disjoint_left.mpr fun _ h k => away k h), Set.disjoint_left.mpr ?_⟩
  rintro P ⟨z, hz, hk⟩ d; exact Set.disjoint_left.mp d hz (interior_subset hk)

lemma hausdorff [LocallyCompactSpace A] : T2Space S(A) := by
  apply t2Space_iff_disjoint_nhds.mpr; intro H K ne; by_contra h
  apply ne; apply ext_group; ext x; constructor
  · exact fun hx => by_contra fun miss => h (separation H K hx miss)
  · exact fun hx => by_contra fun miss => h (separation K H hx miss).symm

lemma cursor_limit {F : ℕ → S(A)} {H : S(A)} : Tendsto F atTop (𝓝 H) ↔
    (∀ K : Set A, IsCompact K → Disjoint (group H : Set A) K →
      ∀ᶠ n in atTop, Disjoint (group (F n) : Set A) K) ∧
    (∀ V : Set A, IsOpen V → ((group H : Set A) ∩ V).Nonempty →
      ∀ᶠ n in atTop, ((group (F n) : Set A) ∩ V).Nonempty) := by
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]; constructor
  · intro h; exact ⟨fun K c => h _ (.inl ⟨K, c, rfl⟩), fun V o => h _ (.inr ⟨V, o, rfl⟩)⟩
  · rintro ⟨hm, hh⟩ _ (⟨K, c, rfl⟩ | ⟨V, o, rfl⟩)
    · exact hm K c
    · exact hh V o

end Subgroups

abbrev multiples (n : ℕ) : S(ℤ) := wrap (AddSubgroup.zmultiples (n : ℤ)) (isClosed_discrete _)

lemma imem (n : ℕ) (k : ℤ) : k ∈ group (multiples n) ↔ (n : ℤ) ∣ k := Int.mem_zmultiples_iff

lemma integer_labels : Bijective multiples := by
  constructor
  · intro a b e; apply Nat.dvd_antisymm
    · apply Int.natCast_dvd_natCast.mp; apply (imem ..).mp
      rw [e]; exact AddSubgroup.mem_zmultiples _
    · apply Int.natCast_dvd_natCast.mp; apply (imem ..).mp
      rw [← e]; exact AddSubgroup.mem_zmultiples _
  · intro H; obtain ⟨i, eq⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top
      Int.zmultiples_one (group H)
    refine ⟨i.natAbs, ext_group (H := multiples i.natAbs) (K := H) ?_⟩
    exact (Int.zmultiples_natAbs i).trans (by simpa using eq)

lemma integer_escape : Tendsto (fun n : ℕ => multiples (n+1)) atTop (𝓝 (multiples 0)) := by
  apply cursor_limit.mpr; constructor
  · intro K c dis; obtain ⟨B, hB⟩ := ((isCompact_iff_finite.mp c).image Int.natAbs).bddAbove
    filter_upwards [eventually_ge_atTop B] with n hn; apply Set.disjoint_left.mpr; intro k km kK
    have nz : k ≠ 0 := fun eq => Set.disjoint_left.mp dis ((imem ..).mpr (by simp [eq])) kK
    have dv := Int.natAbs_dvd_natAbs.mpr ((imem ..).mp km)
    have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv
    have := hB (mem_image_of_mem Int.natAbs kK); simp at bound; omega
  · intro V _ ⟨x, hx, hV⟩; have eq : x = 0 := by simpa using (imem ..).mp hx
    subst x; exact Eventually.of_forall fun _ => ⟨0, (group _).zero_mem, hV⟩

@[expose]
def integerChart : L ≃ₜ S(ℤ) := by
  letI := hausdorff (A := ℤ)
  let e : L ≃ S(ℤ) := label.symm.trans (Equiv.ofBijective multiples integer_labels)
  apply Continuous.homeoOfEquivCompactToT2 (f := e)
  exact (OnePoint.continuous_iff_from_nat _).mpr integer_escape

/-- **Positive indices isolate the nonzero closed subgroups of the integers.**
The one-point compactification of the positive integer labels is homeomorphic to the Chabauty
space of subgroups of the discrete integers. A positive label $n$ marks $n\mathbb Z$, and the
extra point marks the zero subgroup.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, for context on the circle as a quotient group only.
The convergent-sequence model is classical, not stated in this exercise. -/
theorem integer_model : ∃ e : L ≃ₜ S(ℤ), ∀ n, e (label n) = multiples n :=
  ⟨integerChart, fun n => congrArg multiples (label.symm_apply_apply n)⟩

lemma integer_read (n : ℕ) : integerChart (label n) = multiples n :=
  congrArg multiples (label.symm_apply_apply n)

end Topology.IntegerCircleChabauty
