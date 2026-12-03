/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.TateCohomology.FiniteIndexChangeOfGroup

@[expose] public section

open CategoryTheory TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

-- In every degree `n : ℤ`, the unit followed by the counit induces multiplication by the index.
example (H : Subgroup G) [DecidableRel (QuotientGroup.rightRel H)] (A : Rep.{u} k G) :
    (tateCohomologyFunctor (-3)).map ((Rep.resCoindAdjunction k H.subtype).unit.app A) ≫
      (tateCohomologyFunctor (-3)).map ((Rep.coindResAdjunction k H).counit.app A) =
      H.index • 𝟙 (tateCohomology A (-3)) :=
  map_unit_comp_map_counit H A (-3)

-- Shapiro's lemma for Tate cohomology in degree `2`, natural in the representation.
example (H : Subgroup G) [Fintype H] {B B' : Rep.{u} k H} (f : B ⟶ B') :
    (tateCohomologyFunctor (2 : ℕ)).map (Rep.coindMap H.subtype f) ≫ (coindIso H B' 2).hom =
      (coindIso H B 2).hom ≫ (tateCohomologyFunctor (2 : ℕ)).map f :=
  coindIso_hom_naturality H f 2

-- Restriction and corestriction agree with the ones on group cohomology in degree `1`.
example (H : Subgroup G) [Fintype H] (A : Rep.{u} k G) :
    res H A 1 ≫ (isoGroupCohomology 1).hom.app (Rep.res H.subtype A) =
      (isoGroupCohomology 1).hom.app A ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 :=
  res_comp_isoGroupCohomology_hom H A 1

example (H : Subgroup G) [Fintype H] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) :
    cor H A 1 ≫ (isoGroupCohomology 1).hom.app A =
      (isoGroupCohomology 1).hom.app (Rep.res H.subtype A) ≫ groupCohomology.cor H A 1 :=
  cor_comp_isoGroupCohomology_hom H A 1

-- `cor ∘ res` is multiplication by the index, elementwise.
example (H : Subgroup G) [Fintype H] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) (n : ℕ) [NeZero n] (x : tateCohomology A n) :
    (cor H A n).hom ((res H A n).hom x) = H.index • x := by
  have := congrArg (fun φ => φ.hom x) (res_comp_cor H A n)
  simpa using this
