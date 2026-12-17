/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ClarksonShorConfigurationSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

/-! # Triangle configurations with open circumdisk conflicts -/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.Geometry.ClarksonShor

variable {X : Finset (ℝ × ℝ)}

/-- The configurations have exactly three distinct vertices of `X`. A triangle is an unordered
vertex set, so permuting its vertices does not create additional configurations.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Definition 8.2 and the example after Definition 8.3, pp. 78–80.

The finite-subset encoding for triangles on the ground set alone is derived here. -/
def triangleLabels (X : Finset (ℝ × ℝ)) : Finset (Finset X) :=
  (univ : Finset X).powersetCard 3

/-- A conflict is a strictly interior point of a positive-radius circle through the defining
vertices. The circle is unique for a noncollinear triple. No arbitrary ordering of the three
vertices, or choice of coordinates for a circle center, enters the predicate.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Definition 8.2(ii), p. 79. -/
def triangleConflict (A : Finset X) (p : X) : Prop :=
  ∃ o : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
    (∀ a ∈ A, (o.1 - a.val.1) ^ 2 + (o.2 - a.val.2) ^ 2 = r ^ 2) ∧
    (o.1 - p.val.1) ^ 2 + (o.2 - p.val.2) ^ 2 < r ^ 2

/-- The ground-only triangle example as a configuration space. The defining set is the triangle
an unordered triple. The killing set consists of ground points strictly inside a circle through
its vertices (the circumcircle when the vertices are noncollinear). Points on the
circumcircle are not killers. The cap is one, since the defining set determines the label.
The construction has meaning even if the ground set is not in general position.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Definitions 8.2–8.3 and the Delaunay example, pp. 78–80.

Derived here for the variant without artificial far-away vertices. -/
noncomputable def triangleConfigurationSpace (X : Finset (ℝ × ℝ)) :
    ConfigurationSpace X (triangleLabels X) 1 := by
  classical
  refine ⟨Subtype.val, fun A => univ.filter (triangleConflict A.val), ?_, ?_⟩
  · intro A
    refine disjoint_left.mpr fun p hp hk => ?_
    obtain ⟨o, r, _, he, hl⟩ := (mem_filter.mp hk).2
    exact hl.ne (he p hp)
  · intro A
    apply card_le_one_iff.mpr
    intro p q hp hq
    exact Subtype.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

/-- The ground-only triangle configuration space has dimension three as soon as there
are three ground points. This uses unordered triples, even in a degenerate ground set.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Definition 8.3 and the triangle example on pp. 79–80.

Derived here for the ground-only construction. -/
theorem triangleConfigurationSpace_dimension (X : Finset (ℝ × ℝ)) (hX : 3 ≤ X.card) :
    (triangleConfigurationSpace X).dimension = 3 := by
  classical
  have hc (A : triangleLabels X) : A.val.card = 3 :=
    (mem_powersetCard.mp A.property).2
  have he : (triangleLabels X).Nonempty := by
    unfold triangleLabels
    apply powersetCard_nonempty.mpr
    simpa using hX
  apply le_antisymm
  · exact ((triangleConfigurationSpace X).dimension_le_iff).mpr fun A => le_of_eq (hc A)
  · obtain ⟨A, hA⟩ := he
    have h := ((triangleConfigurationSpace X).dimension_le_iff).mp le_rfl ⟨A, hA⟩
    change A.card ≤ _ at h
    rwa [hc ⟨A, hA⟩] at h

/-- A triangle is active exactly when its three vertices are in the sample and no sample point
lies strictly inside any circle through the three vertices. For noncollinear triples this is the
empty-circle criterion for the unique circumdisk, not an existence claim for a triangulation.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.1 and Definition 8.2, pp. 78–79.

Derived here by reading the active predicate of the pinned configuration-space model. -/
theorem mem_triangleConfigurationSpace_active_iff {R : Finset X} {A : triangleLabels X} :
    A ∈ (triangleConfigurationSpace X).active R ↔
      A.val ⊆ R ∧ ∀ p ∈ R, ¬triangleConflict A.val p := by
  classical
  rw [ConfigurationSpace.mem_active_iff]
  change A.val ⊆ R ∧ Disjoint (univ.filter (triangleConflict A.val)) R ↔ _
  simp only [Finset.disjoint_left, mem_filter, mem_univ, true_and]
  exact and_congr_right fun _ => ⟨fun h p hp hk => h hk hp, fun h p hk hp => h p hp hk⟩

end Cslib.Algorithms.Lean.Geometry.ClarksonShor
