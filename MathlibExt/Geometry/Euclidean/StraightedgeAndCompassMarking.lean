/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Finite.Basic

/-!
# Marking an intersection in a straightedge-and-compass construction

The mark rule depends only on the drawn curves, not on which points are already marked.
Curves are represented by their point sets. A mark can be made at a point of a finite
intersection; this also ensures the intersection is nonempty.
-/

@[expose] public section

open Set

namespace MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

variable {L : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}

/-- **Legal intersection marks.** A point `p` may be marked using the available curves `curves`
in the real Euclidean plane if it belongs to the finite intersection of two of those curves.
A singleton intersection, such as a tangency, is allowed. -/
def Markable (curves : Set (Set (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ L ∈ curves, ∃ K ∈ curves, (L ∩ K).Finite ∧ p ∈ L ∩ K

/-- **Marking with a single carrier.** When the only available carrier is `L`, a mark would be
legal exactly if `L` itself were finite and contained the proposed point. In particular drawing
one complete line, regardless of repetition, does not allow any mark. -/
theorem markable_singleton_iff : Markable {L} p ↔ L.Finite ∧ p ∈ L := by
  simp [Markable]

end MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
