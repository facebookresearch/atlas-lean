/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomFrontFamily

/-!
# Transporting endpoints of compatible families

For equalities x = x′ and y = y′ in a simplicially enriched category, transport a compatible
last-interval family to Hom(x′, y′). The family is determined by its component Hom maps, and
endpoint transport leaves the constructed coherent simplex equal to the original one.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomFrontFamilyTransport
open SimplicialEnrichment HomFrontFamily
variable {C : Carrier.{u}} {n : ℕ} {x y x' y' : C}

/-- Compatible families with equal maps at every front index are equal. -/
theorem family_ext {P Q : Family x y n} (h : ∀ i, P.map i = Q.map i) : P = Q := by
  cases P with
  | mk f hf =>
    cases Q with
    | mk g hg =>
      have he : f = g := funext h
      subst g
      rfl

/-- Transport a compatible family along the equalities x = x′ and y = y′. -/
def retarget (hx : x = x') (hy : y = y') (P : Family x y n) : Family x' y' n where
  map i := P.map i ≫ EnrichedHomEqualityTransport.hom hx hy
  map_comp i j q p r :=
    congrArg
      ((EnrichedHomEqualityTransport.hom (V := SSet.{u}) (C := C) hx hy).app q)
      (P.map_comp i j q p r)

/-- Transport along reflexive endpoint equalities is the identity on families. -/
theorem retarget_refl (P : Family x y n) : retarget rfl rfl P = P :=
  family_ext (fun i => Category.comp_id (P.map i))

/-- The simplex of an endpoint-transported family equals the original simplex. -/
theorem simplex_retarget (hx : x = x') (hy : y = y') (P : Family x y n) :
    simplex x y P = simplex x' y' (retarget hx hy P) := by
  subst x'
  subst y'
  exact congrArg (simplex x y) (retarget_refl P).symm

end CategoryTheory.CoherentRealization.HomFrontFamilyTransport
