/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentFullBoundaryFaces

/-!
# Objects of a coherent-nerve boundary simplex

For a boundary map ∂Δ[n+2] → N(C), each vertex determines an object of C. Horn restriction
preserves those objects. The j-face functor sends its t-vertex to the boundary object indexed by
j.succAbove t.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.BoundaryFaces
open SimplicialEnrichment

variable {C : Carrier.{u}} {n : ℕ}
  (f : (∂Δ[n + 2] : SSet.{u}) ⟶ coherentNerveFunctor.obj C)

/-- The object of C determined by vertex t of the boundary simplex. -/
def object (t : Fin (n + 3)) : C := HornFaces.object (horn f (1 : Fin (n + 3))) t

/-- Every horn restriction determines the same object at each boundary vertex. -/
theorem object_horn (i t : Fin (n + 3)) :
    HornFaces.object (horn f i) t = object f t := rfl

/-- The j-face functor sends t to the boundary object at j.succAbove t. -/
theorem faceFunctor_obj (j : Fin (n + 3)) (t : coherentSimplex.{u} ⦋n + 1⦌) :
    (faceFunctor f j).obj t = object f (j.succAbove t.as.down) := by
  classical
  let i : Fin (n + 3) := if j = 0 then 1 else 0
  have hi : j ≠ i := by
    dsimp [i]
    split_ifs with h
    · subst j
      intro h01
      have hval := congrArg Fin.val h01
      change 0 = 1 at hval
      omega
    · exact h
  exact (congrArg (fun F : coherentSimplex.{u} ⦋n + 1⦌ ⟶ C => F.obj t)
    (horn_face f i j hi).symm).trans
      ((HornFaces.faceFunctor_obj (horn f i) j hi t).trans (object_horn f i _))

end CategoryTheory.CoherentRealization.BoundaryFaces
