/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ClarksonShorTriangles
public import WantedExt.ComputerScience.DelaunayTriangulationWanted
public import Batteries.Util.ProofWanted

/-! # Delaunay faces of the active triangle configuration space -/

@[expose] public section

open Finset Cslib.Algorithms.Lean.Geometry

namespace Cslib.Algorithms.Lean.Geometry.ClarksonShor

variable {X : Finset (ℝ × ℝ)}

/-- The unordered circumdisk predicate is the pinned ordered circumcircle predicate on any
presentation of the same three vertices.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.1 and Definition 8.2(ii), pp. 78–79.

Derived here by applying the circle equations to the three vertices. -/
theorem triangleConflict_iff_inCircumcircleInterior (a b c p : X) :
    triangleConflict {a, b, c} p ↔ inCircumcircleInterior a.val b.val c.val p.val := by
  unfold triangleConflict inCircumcircleInterior
  constructor
  · rintro ⟨o, r, hr, he, hd⟩
    exact ⟨o, r, hr, he a (by simp), he b (by simp), he c (by simp), hd⟩
  · rintro ⟨o, r, hr, ha, hb, hc, hd⟩
    refine ⟨o, r, hr, ?_, hd⟩
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption

/-- Each face of an existing Delaunay triangulation of the sample corresponds to an active
configuration. This is the forward inclusion only and doesn't assume either existence or
uniqueness of the triangulation.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.1, the only-if direction, and Definition 8.2. -/
theorem delaunay_face_is_active {R : Finset X} {tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (ht : isTriangulation (R.image Subtype.val) tris)
    (hd : isDelaunay (R.image Subtype.val) tris) {t} (htm : t ∈ tris) :
    ∃ A ∈ (triangleConfigurationSpace X).active R,
      A.val.image Subtype.val = {t.1, t.2.1, t.2.2} := by
  obtain ⟨ha, hb, hc⟩ := ht.1 t htm
  obtain ⟨a, har, hae⟩ := mem_image.mp ha
  obtain ⟨b, hbr, hbe⟩ := mem_image.mp hb
  obtain ⟨c, hcr, hce⟩ := mem_image.mp hc
  have h := ht.2.2.1 t htm
  have hab : a ≠ b := fun he => h.1 (hae.symm.trans ((congrArg Subtype.val he).trans hbe))
  have hac : a ≠ c := fun he => h.2.1 (hae.symm.trans ((congrArg Subtype.val he).trans hce))
  have hbc : b ≠ c := fun he => h.2.2.1 (hbe.symm.trans ((congrArg Subtype.val he).trans hce))
  let A : triangleLabels X := ⟨{a, b, c}, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
      card_singleton]⟩⟩
  refine ⟨A, mem_triangleConfigurationSpace_active_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    change p ∈ ({a, b, c} : Finset X) at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · intro p hp hK
    have hi := (triangleConflict_iff_inCircumcircleInterior a b c p).mp hK
    rw [hae, hbe, hce] at hi
    exact hd t htm p.val (mem_image_of_mem Subtype.val hp) hi
  · simp [A, hae, hbe, hce]

/-- **Delaunay example of a configuration space.** For a finite set of planar points with
no three collinear and no four cocircular, every sample of at least three points admits a
Delaunay triangulation. Its faces, as unordered vertex sets, are exactly the active triangle
configurations. The forward inclusion is proved separately; existence and completeness of
empty-circle triangles remain to be established here.

Source: ETH Zürich, [*Computational Geometry*, autumn 2013, Chapter 8](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf),
Lemma 8.1, Definitions 8.2–8.3 and the Delaunay example, pp. 78–80.

The ground-only formulation uses the pinned triangulation and general-position predicates. -/
theorem_wanted triangleConfigurationSpace_active_eq_delaunay_faces (X : Finset (ℝ × ℝ))
    (hgen3 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c →
      ¬Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hgen4 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ¬cocircular a b c d)
    (R : Finset X) (hR : 3 ≤ R.card) :
    let sample := R.image Subtype.val
    let faces (tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
      tris.image (fun t => ({t.1, t.2.1, t.2.2} : Finset (ℝ × ℝ)))
    (∃ tris, isTriangulation sample tris ∧ isDelaunay sample tris) ∧
      ∀ tris, isTriangulation sample tris → isDelaunay sample tris →
        ((triangleConfigurationSpace X).active R).image (fun A => A.val.image Subtype.val) =
          faces tris

end Cslib.Algorithms.Lean.Geometry.ClarksonShor
