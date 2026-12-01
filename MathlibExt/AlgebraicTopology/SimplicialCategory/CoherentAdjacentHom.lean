/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomUnitsAndEmpty

/-!
# Path nerves for adjacent endpoints

For a linear order J and endpoints a ≤ b, an interval with no vertices other than a and b has a
singleton path poset. Its nerve is isomorphic to the simplicial tensor unit, via the constant
chain at the endpoint path.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.AdjacentHom
open SimplicialEnrichment
variable {J : Type u} [LinearOrder J] (a b : J) (hab : a ≤ b)

/-- For a ≤ b, the interval path with vertex set {a, b}. -/
def endpointPath : SimplicialThickening.Path a b where
  I := {a, b}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le k := by rintro (rfl | rfl); exacts [le_rfl, hab]
  le_right k := by rintro (rfl | rfl); exacts [hab, le_rfl]

/-- If every k with a ≤ k ≤ b equals a or b, every path from a to b is the endpoint path. -/
theorem path_eq (hAdj : ∀ k : J, a ≤ k → k ≤ b → k = a ∨ k = b)
    (p : SimplicialThickening.Path a b) : p = endpointPath a b hab := by
  apply SimplicialThickening.Path.ext
  ext k
  constructor
  · intro hk
    exact hAdj k (p.left_le k hk) (p.le_right k hk)
  · rintro (rfl | rfl)
    exacts [p.left, p.right]

/-- The simplicial map constant at the path {a, b}, for endpoints a ≤ b. -/
def fromUnit : 𝟙_ SSet.{u} ⟶ nerve (SimplicialThickening.Path a b) where
  app q := ↾fun _ => (Functor.const (Fin (q.unop.len + 1))).obj (endpointPath a b hab)
  naturality q r f := by ext t; rfl

/-- If [a, b] contains only its endpoints, the path nerve from a to b is isomorphic to the
simplicial tensor unit.
-/
def unitIso (hAdj : ∀ k : J, a ≤ k → k ≤ b → k = a ∨ k = b) :
    𝟙_ SSet.{u} ≅ nerve (SimplicialThickening.Path a b) where
  hom := fromUnit a b hab
  inv := CartesianMonoidalCategory.toUnit _
  hom_inv_id := by ext q p; rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    refine Functor.ext (fun i => (path_eq a b hab hAdj (p.obj i)).symm) ?_
    intro i j f
    apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

/-- The degree-zero value of fromUnit is the vertex represented by the endpoint path. -/
theorem unit_vertex : (fromUnit a b hab).app (op ⦋0⦌) PUnit.unit =
    ComposableArrows.mk₀ (endpointPath a b hab) := rfl

/-- The lifted two-element ordinal consists of the vertices ULift.up 0 and ULift.up 1. -/
theorem finTwo_vertices (k : ULift.{u} (Fin 2)) :
    k = ULift.up (0 : Fin 2) ∨ k = ULift.up (1 : Fin 2) := by
  by_cases h₀ : k.down = 0
  · exact Or.inl (ULift.ext h₀)
  · right
    apply ULift.ext
    apply Fin.ext
    have hN : k.down.val ≠ 0 := fun h => h₀ (Fin.ext h)
    have hK := k.down.isLt
    change k.down.val = 1
    omega

end CategoryTheory.CoherentRealization.AdjacentHom
