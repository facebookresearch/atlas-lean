/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
openai/math, lean/ComparatorChallenges/TriangleFace.lean (3344da59991ed94f9ba711217b29c1d760badfa6).
No copyright holder is stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic

/-!
# Minimal convex faces

A point of a convex set lies in a smallest convex extreme subset of that set. The definition
uses the intersection of all convex extreme subsets containing the point.
-/

public section

namespace Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The intersection of all convex extreme subsets of `P` containing `x`. If there are none,
this intersection is `Set.univ`; in particular that is the value when `x ∉ P`. -/
def minimalConvexFace (P : Set E) (x : E) : Set E :=
  ⋂₀ {F | Convex ℝ F ∧ IsExtreme ℝ P F ∧ x ∈ F}

/-- Every convex extreme subset in the intersection contains the specified point. -/
theorem mem_minimalConvexFace (P : Set E) (x : E) : x ∈ P.minimalConvexFace x := by
  rw [minimalConvexFace, mem_sInter]
  exact fun F hF => hF.2.2

/-- The minimal convex face is contained in any convex extreme subset containing the point. -/
theorem minimalConvexFace_subset {P F : Set E} {x : E} (hF : Convex ℝ F)
    (he : IsExtreme ℝ P F) (hx : x ∈ F) : P.minimalConvexFace x ⊆ F := by
  rw [minimalConvexFace]
  exact sInter_subset_of_mem ⟨hF, he, hx⟩

/-- The minimal convex face is convex, even when the intersection is empty as a family. -/
theorem convex_minimalConvexFace (P : Set E) (x : E) : Convex ℝ (P.minimalConvexFace x) := by
  rw [minimalConvexFace]
  exact convex_sInter fun _ hF => hF.1

/-- For a point in a convex set, the family is nonempty and its intersection is extreme. -/
theorem isExtreme_minimalConvexFace {P : Set E} {x : E} (hP : Convex ℝ P) (hx : x ∈ P) :
    IsExtreme ℝ P (P.minimalConvexFace x) := by
  rw [minimalConvexFace]
  exact isExtreme_sInter ⟨P, hP, IsExtreme.refl ℝ P, hx⟩ (fun _ hF => hF.2.1)

/-- A point outside `P` belongs to no extreme subset of `P`, so the intersection is universal. -/
theorem minimalConvexFace_eq_univ_of_not_mem {P : Set E} {x : E} (hx : x ∉ P) :
    P.minimalConvexFace x = univ := by
  ext y
  rw [minimalConvexFace, mem_sInter]
  exact ⟨fun _ => mem_univ y, fun _ _ hF => (hx (hF.2.1.subset hF.2.2)).elim⟩

end Set
