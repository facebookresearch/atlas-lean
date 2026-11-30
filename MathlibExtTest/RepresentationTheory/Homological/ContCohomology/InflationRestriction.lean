/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationRestriction

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationRestriction`. -/

open CategoryTheory

namespace MathlibExtTest.InflationRestriction

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- Restriction is the map induced by the inclusion and the identity.
example (H : Subgroup G) (A : TopRep k G) (n : ℕ) :
    ContinuousCohomology.restriction H A n =
      ContinuousCohomology.map ⟨H.subtype, continuous_subtype_val⟩ (𝟙 _) n :=
  rfl

-- The class of `g` acts on `A^H` by `A.ρ g`.
example (A : TopRep k G) (H : Subgroup G) [H.Normal] (g : G)
    (x : Representation.invariants (A.ρ.toRepresentation.comp H.subtype)) :
    Subtype.val ((A.quotientToInvariants H).ρ (QuotientGroup.mk g) x) = A.ρ g x.1 :=
  rfl

-- The underlying representation of `A^H` is Mathlib's.
example (A : TopRep k G) (H : Subgroup G) [H.Normal] :
    (A.quotientToInvariants H).ρ.toRepresentation =
      A.ρ.toRepresentation.quotientToInvariants H :=
  TopRep.toRepresentation_quotientToInvariants A H

-- Inflation has the stated source and target.
noncomputable example (H : Subgroup G) [H.Normal] (A : TopRep k G) (n : ℕ) :
    continuousCohomology n (A.quotientToInvariants H) ⟶ continuousCohomology n A :=
  ContinuousCohomology.inflation H A n

namespace ShadowCheck

open ContinuousCohomology TopRep

-- Under `open ContinuousCohomology TopRep`, `res` is still Mathlib's `TopRep.res`.
noncomputable example {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
    (X : TopRep k G) (Y : TopRep k H) (f : res φ X ⟶ Y) (n : ℕ) :
    continuousCohomology n X ⟶ continuousCohomology n Y :=
  map φ f n

end ShadowCheck

end MathlibExtTest.InflationRestriction
