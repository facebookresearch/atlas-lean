/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.Support

/-!
# Supported sets, supported relations, and orbit-finiteness

A group acts on an atom type and on carriers of interest. Fixing finitely many atoms pointwise
can leave a set invariant without leaving it invariant under the entire group. Orbit-finiteness
asks for finitely many orbits of the pointwise stabilizer of some finite support of the set.
This is the action-based formulation of [Klin and Łełyk, §3](https://arxiv.org/abs/1803.06752v3).
-/

public section

namespace Cslib.Nominal

open scoped Pointwise

variable {G A X P : Type*} [Group G] [MulAction G A]

/-- A set is supported by `S` exactly when membership is invariant under every element
of the subgroup fixing the atoms of `S` pointwise. -/
theorem set_support_iff [MulAction G X] {S : Finset A} {K : Set X} :
    MulAction.Supports G (S : Set A) K ↔
      ∀ (g : fixingSubgroup G (S : Set A)) x, g • x ∈ K ↔ x ∈ K := by
  constructor
  · intro hs g x
    have hK : (g : G) • K = K :=
      hs g (fun {a} ha => (mem_fixingSubgroup_iff G).mp g.property a ha)
    change (g : G) • x ∈ K ↔ x ∈ K
    calc
      (g : G) • x ∈ K ↔ (g : G) • x ∈ (g : G) • K := by rw [hK]
      _ ↔ x ∈ K := Set.smul_mem_smul_set_iff
  · intro hs g hg
    let g' : fixingSubgroup G (S : Set A) := ⟨g, (mem_fixingSubgroup_iff G).mpr fun _ ha => hg ha⟩
    ext z
    let x := g⁻¹ • z
    have he : g • x = z := smul_inv_smul g z
    rw [← he, Set.smul_mem_smul_set_iff]
    exact (hs g' x).symm

/-- The support of a binary relation is the support of its graph under the diagonal action on
pairs. -/
def SupportsRelation [MulAction G X] [MulAction G P] (S : Finset A) (R : X → P → Prop) : Prop :=
  MulAction.Supports G (S : Set A) {p : X × P | R p.1 p.2}

/-- A relation is supported by `S` if applying the same element fixing `S` pointwise to both
arguments leaves the relation unchanged. -/
theorem supportsRelation_iff [MulAction G X] [MulAction G P] {S : Finset A} {R : X → P → Prop} :
    SupportsRelation (G := G) S R ↔
      ∀ (g : fixingSubgroup G (S : Set A)) x p, R (g • x) (g • p) ↔ R x p := by
  rw [SupportsRelation, set_support_iff (X := X × P)]
  exact ⟨fun h g x p => h g (x, p), fun h g ⟨x, p⟩ => h g x p⟩

/-- A set is orbit-finite when it has a finite support `S` and a finite set of representatives
in the set whose orbits under the subgroup fixing `S` pointwise cover it. -/
@[expose] def OrbitFinite [MulAction G X] (K : Set X) : Prop :=
  ∃ S : Finset A, MulAction.Supports G (S : Set A) K ∧
    ∃ reps : Set X, reps.Finite ∧ reps ⊆ K ∧
      ∀ x ∈ K, ∃ y ∈ reps, x ∈ MulAction.orbit (fixingSubgroup G (S : Set A)) y

/-- Every finite supported set is orbit-finite, taking each member as a representative. -/
theorem orbitFinite_of_finite [MulAction G X] {S : Finset A} {K : Set X}
    (hS : MulAction.Supports G (S : Set A) K) (hK : K.Finite) : OrbitFinite (G := G) (A := A) K :=
  ⟨S, hS, K, hK, Set.Subset.rfl, fun x hx => ⟨x, hx, MulAction.mem_orbit_self x⟩⟩

/-- If the group fixes every element of the carrier, orbit-finiteness is ordinary finiteness. -/
theorem orbitFinite_iff_finite_of_trivial [MulAction G X] (h : ∀ (g : G) (x : X), g • x = x)
    {K : Set X} : OrbitFinite (G := G) (A := A) K ↔ K.Finite := by
  constructor
  · rintro ⟨S, _, reps, hr, _, hcover⟩
    apply hr.subset
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    change (g : G) • y = x at hg
    rw [h g y] at hg
    exact hg ▸ hy
  · intro hK
    apply orbitFinite_of_finite (S := ∅) _ hK
    apply set_support_iff.mpr
    intro g x
    change (g : G) • x ∈ K ↔ x ∈ K
    rw [h g x]

end Cslib.Nominal
