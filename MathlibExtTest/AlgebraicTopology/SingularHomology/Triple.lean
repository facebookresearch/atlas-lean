/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Triple
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.TripleSequenceExact
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases

/-! # Tests for the quotient-chain triple sequence -/

open CategoryTheory Limits Metric HomologicalComplex
open AlgebraicTopology SingularTriple

private abbrev G := AddCommGrpCat.of ℤ
private abbrev X := TopCat.of (EuclideanSpace ℝ (Fin 2))
private noncomputable abbrev A : Set X := sphere 0 1
private noncomputable abbrev T := ofSubsets (X := X) (A := A) (B := ∅) (Set.empty_subset _)
private noncomputable abbrev P := topTriplePair02.obj T
private noncomputable abbrev U := topTriplePair01.obj T

private lemma emptyMiddle (k : ℕ) (hk : k ≠ 0) :
    IsZero ((relativeSingularHomologyIntFunctor AddCommGrpCat.{0} G k).obj P) := by
  have : IsEmpty P.snd := inferInstanceAs (IsEmpty (∅ : Set X))
  let e := ((relativeSingularHomologyNatToIntIso _ G k).app P) ≪≫
    (singularHomologyEmptyPairObjIso _ G P k).symm
  exact (isZero_singularHomology_of_contractible AddCommGrpCat.{0} G k hk X).of_iso e

-- For ∅ ⊆ S¹ ⊆ ℝ², the triple boundary is an isomorphism onto a genuine copy of ℤ,
-- with all integer coordinates achieved uniquely. This is not exactness of a zero sequence.
example : ∃ e : (relativeSingularHomologyIntFunctor AddCommGrpCat.{0} G (2 - 1)).obj U ≅ G,
    ∀ k : ℤ, ∃! z, e.hom (boundary G T 2 z) = k := by
  have : IsEmpty U.snd := inferInstanceAs (IsEmpty (∅ : Set X))
  let S : U.fst ≅ TopCat.sphere.{0} 1 := TopCat.isoOfHomeo Homeomorph.ulift.symm
  let e := ((relativeSingularHomologyNatToIntIso _ G 1).app U) ≪≫
    (singularHomologyEmptyPairObjIso _ G U 1).symm ≪≫
    ((singularHomologyFunctor _ 1).obj G).mapIso S ≪≫ sphereHomologyDiagonalIso G 1 (by decide)
  have : IsIso (boundary G T 2) := by
    rw [boundary_eq_tripleBoundaryNatTrans]
    exact TopPair.HomologyTheoryData.IsExact.isIso_tripleBoundary_of_isZero_pair02
      (singularHomologyIntData _ G) 2 T (emptyMiddle 2 (by decide))
      (by norm_num; exact emptyMiddle 1 (by decide))
  have hdeg : (2 - 1 : ℤ) = 1 := by decide
  let e' : (relativeSingularHomologyIntFunctor _ G (2 - 1)).obj U ≅ G := hdeg.symm ▸ e
  refine ⟨e', fun k => ?_⟩
  exact (ConcreteCategory.bijective_of_isIso (boundary G T 2 ≫ e'.hom)).existsUnique k

-- If the two subspaces coincide, the middle-to-last map in the actual short exact sequence
-- is an isomorphism for any abelian coefficient group.
example {Z : TopCat.{0}} (A : Set Z) (G : AddCommGrpCat.{0}) :
    IsIso ((chains G (ofSubsets (Set.Subset.refl A))).g) := by
  let T := ofSubsets (Set.Subset.refl A)
  have : IsIso (topTriplePair02To12.app T) := by
    let g : topTriplePair12.obj T ⟶ topTriplePair02.obj T := TopPair.ofHom (𝟙 _) (𝟙 _) (by ext; rfl)
    exact ⟨⟨g, by ext <;> rfl, by ext <;> rfl⟩⟩
  rw [chains_g]
  exact inferInstanceAs (IsIso ((relativeSingularChainFunctor _ G).map (topTriplePair02To12.app T)))
