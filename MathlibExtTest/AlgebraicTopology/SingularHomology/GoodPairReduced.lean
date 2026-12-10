/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.GoodPairReduced

/-!
# Computing reduced quotient homology via the relative collapse map
-/

open CategoryTheory AlgebraicTopology Topology

-- Degree zero uses reduced homology, without any connectedness assumption on the quotient.
example {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    let R := AddCommGrpCat.of ℤ
    let Q := TopPair.ofSubset (q '' A)
    ∃ e : (relativeSingularHomologyFunctor _ R 0).obj (TopPair.ofSubset A) ≅
        reducedSingularHomology _ R 0 Y,
      e.hom ≫ ((reducedSingularHomologyι _ R 0).app Y ≫ singularHomologyPairQuotientMap _ R Q 0) =
        (relativeSingularHomologyFunctor _ R 0).map
          (TopPair.ofSubsetHom q (Set.mapsTo_image q A)) := by
  intro R Q
  obtain ⟨_, s, hs, h⟩ := relativeSingularHomology_goodPair_quotient 0 q hq hA hker
  let f := (relativeSingularHomologyFunctor _ R 0).map
    (TopPair.ofSubsetHom q (Set.mapsTo_image q A))
  have : IsIso (f ≫ s.hom) := h
  refine ⟨asIso (f ≫ s.hom), ?_⟩
  change (f ≫ s.hom) ≫ _ = f
  rw [← hs, Category.assoc, s.hom_inv_id, Category.comp_id]

-- At degree -1 this exercises the integer-graded theorem, including its specified map.
example {X Y : TopCat.{0}} (q : X ⟶ Y) (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    let E := singularHomologyIntData AddCommGrpCat.{0} (AddCommGrpCat.of ℤ)
    let B : PointedTopCat := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit (q hA.1.choose)))
    let Q := TopPair.ofSubset (q '' A)
    let qStar := (E.Hₚ (-1)).map (TopPair.ofSubsetHom q (Set.mapsTo_image q A))
    ∃ e : (E.Hₚ (-1)).obj (TopPair.ofSubset A) ≅ (E.reducedH (-1)).obj B,
      e.hom ≫ ((TopPair.HomologyTheoryData.IsExact.reducedToPointedH E (-1)).app B ≫
        E.toRelative (-1) Q) = qStar := by
  intro E B Q qStar
  obtain ⟨_, s, hs, h⟩ := relativeSingularHomologyInt_goodPair_quotient (-1) q hq hA hker
  have : IsIso (qStar ≫ s.hom) := h
  refine ⟨asIso (qStar ≫ s.hom), ?_⟩
  change (qStar ≫ s.hom) ≫ _ = qStar
  rw [← hs, Category.assoc, s.hom_inv_id, Category.comp_id]
