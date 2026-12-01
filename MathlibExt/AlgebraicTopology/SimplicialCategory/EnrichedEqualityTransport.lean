/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import MathlibExt.CategoryTheory.Enriched.HomEqualityTransport

/-!
# Identities and composition under endpoint equalities

In a simplicial category, equalities of objects induce equality transports between Hom objects.
These transports preserve enriched identities and composition. Consequently, an identity-preserving
map or a composition-preserving triple of Hom maps remains so after its target endpoints are
replaced by equal objects.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.EqualityTransport
variable {C : Carrier.{u}}

/-- For simplicial categories `A,C`, objects `a,x,x′`, an equality `hx : x = x′` and a Hom map `d`
carrying the enriched identity at `a` to that at `x`, the composite `d ≫ hom hx hx` carries it
to the identity at `x′`. -/
theorem identity_retarget {A : Carrier.{u}} (a : A) {x x' : C} (hx : x = x')
    (d : (a ⟶[SSet.{u}] a) ⟶ (x ⟶[SSet.{u}] x))
    (hd : eId SSet.{u} a ≫ d = eId SSet.{u} x) :
    eId SSet.{u} a ≫ (d ≫ EnrichedHomEqualityTransport.hom hx hx) = eId SSet.{u} x' :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ EnrichedHomEqualityTransport.hom hx hx) hd).trans
      (EnrichedHomEqualityTransport.identity hx))

/-- For simplicial categories `A,C`, Hom maps `f,g,h` satisfying the composition equation at
`a,b,c` and `x,y,z`, and equalities `hx : x = x′`, `hy : y = y′`, `hz : z = z′`, transporting
their target endpoints preserves the composition equation at `x′,y′,z′`. -/
theorem composition_retarget {A : Carrier.{u}} (a b c : A) {x x' y y' z z' : C}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (f : (a ⟶[SSet.{u}] b) ⟶ (x ⟶[SSet.{u}] y))
    (g : (b ⟶[SSet.{u}] c) ⟶ (y ⟶[SSet.{u}] z))
    (h : (a ⟶[SSet.{u}] c) ⟶ (x ⟶[SSet.{u}] z))
    (hc : eComp SSet.{u} a b c ≫ h = (f ⊗ₘ g) ≫ eComp SSet.{u} x y z) :
    eComp SSet.{u} a b c ≫ (h ≫ EnrichedHomEqualityTransport.hom hx hz) =
      ((f ≫ EnrichedHomEqualityTransport.hom hx hy) ⊗ₘ
        (g ≫ EnrichedHomEqualityTransport.hom hy hz)) ≫ eComp SSet.{u} x' y' z' := by
  subst x'
  subst y'
  subst z'
  simpa only [EnrichedHomEqualityTransport.hom, eqToHom_refl, Category.comp_id] using hc

end CategoryTheory.SimplicialEnrichment.EqualityTransport
