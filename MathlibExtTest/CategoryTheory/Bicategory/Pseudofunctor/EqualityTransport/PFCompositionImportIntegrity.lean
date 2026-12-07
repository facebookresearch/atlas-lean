/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.PFComposition

/-!
# Typed clients for the composed pseudofunctor comparisons

Both exported theorems are restated at the module's own generality: three
bicategories in independent universe groups, arbitrary pseudofunctors, objects
and 1-cells, and no hypothesis the library does not take.

Each statement keeps both coherence hypotheses exactly as the library takes
them — that the first pseudofunctor's own comparison is an equality transport,
and that the second pseudofunctor's comparison is one **at the first's image**,
that is at the object `P.obj a` and at the 1-cells `P.map f` and `P.map g`.
The last two clients supply those hypotheses from pointwise assumptions, which
fixes where each one is read and shows the image arguments are the crossing
point of the two comparisons.
-/

namespace MathlibExtTest.PseudofunctorEqualityTransportComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor

universe uX vX wX uY vY wY uZ vZ wZ

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]
  {Z : Type uZ} [Bicategory.{wZ, vZ} Z]

/-! ## The two exported comparisons -/

-- The composed unit comparison, from both unit hypotheses.
example (P : X ⥤ᵖ Y) (Q : Y ⥤ᵖ Z) (a : X)
    (hP : IsEqualityTransport (P.mapId a))
    (hQ : IsEqualityTransport (Q.mapId (P.obj a))) :
    IsEqualityTransport ((P.comp Q).mapId a) :=
  isEqualityTransport_compMapId P Q a hP hQ

-- The composed compositor, from both compositor hypotheses.
example (P : X ⥤ᵖ Y) (Q : Y ⥤ᵖ Z) {a b c : X} (f : a ⟶ b) (g : b ⟶ c)
    (hP : IsEqualityTransport (P.mapComp f g))
    (hQ : IsEqualityTransport (Q.mapComp (P.map f) (P.map g))) :
    IsEqualityTransport ((P.comp Q).mapComp f g) :=
  isEqualityTransport_compMapComp P Q f g hP hQ

/-! ## The second hypothesis is read at the first pseudofunctor's image -/

-- At the image object `P.obj a`, not at `a`.
example (P : X ⥤ᵖ Y) (Q : Y ⥤ᵖ Z) (a : X)
    (hP : IsEqualityTransport (P.mapId a))
    (hQ : ∀ b : Y, IsEqualityTransport (Q.mapId b)) :
    IsEqualityTransport ((P.comp Q).mapId a) :=
  isEqualityTransport_compMapId P Q a hP (hQ (P.obj a))

-- At the image 1-cells `P.map f` and `P.map g`.
example (P : X ⥤ᵖ Y) (Q : Y ⥤ᵖ Z) {a b c : X} (f : a ⟶ b) (g : b ⟶ c)
    (hP : IsEqualityTransport (P.mapComp f g))
    (hQ : ∀ {x y z : Y} (u : x ⟶ y) (v : y ⟶ z),
      IsEqualityTransport (Q.mapComp u v)) :
    IsEqualityTransport ((P.comp Q).mapComp f g) :=
  isEqualityTransport_compMapComp P Q f g hP (hQ (P.map f) (P.map g))

/-! ## Exported names -/

#check @CategoryTheory.isEqualityTransport_compMapId
#check @CategoryTheory.isEqualityTransport_compMapComp

#print axioms CategoryTheory.isEqualityTransport_compMapId
#print axioms CategoryTheory.isEqualityTransport_compMapComp

end MathlibExtTest.PseudofunctorEqualityTransportComposition
