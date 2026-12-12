/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindLowDegree

open CategoryTheory TateCohomology

-- The statements elaborate, including the degree-zero bridge now available for every finite group.
#check @TateCohomology.coindIsoZero
#check @TateCohomology.zeroBridge

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (H : Subgroup G) [Fintype H]

-- If `Ĥ⁰(H, B)` vanishes, then so does `Ĥ⁰(G, Coind_H^G B)`.
example (B : Rep.{u} k H) (h : Limits.IsZero (tateCohomology B 0)) :
    Limits.IsZero (tateCohomology (Rep.coind H.subtype B) 0) :=
  h.of_iso (coindIsoZero H B)

-- The isomorphism and its inverse compose to the identity.
example (B : Rep.{u} k H) :
    (coindIsoZero H B).hom ≫ (coindIsoZero H B).inv = 𝟙 _ :=
  (coindIsoZero H B).hom_inv_id

#check @TateCohomology.coindIsoNegOne
#check @TateCohomology.negOneBridge

-- If `Ĥ⁻¹(H, B)` vanishes, then so does `Ĥ⁻¹(G, Coind_H^G B)`.
example (B : Rep.{u} k H) (h : Limits.IsZero (tateCohomology B (-1))) :
    Limits.IsZero (tateCohomology (Rep.coind H.subtype B) (-1)) :=
  h.of_iso (coindIsoNegOne H B)

-- The inverse of the degree `-1` isomorphism followed by the isomorphism is the identity.
example (B : Rep.{u} k H) :
    (coindIsoNegOne H B).inv ≫ (coindIsoNegOne H B).hom = 𝟙 _ :=
  (coindIsoNegOne H B).inv_hom_id
