/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Excision
import Mathlib.Data.ZMod.Basic

/-! # Tests for cohomological excision and relative generators -/

open AlgebraicTopology CategoryTheory Limits HomologicalComplex Set Opposite

-- In (X,X) every simplex factors through the subspace, so there are no relative generators.
example (X : TopCat) (n : ℕ) : IsEmpty (relativeSimplexIndex (TopPair.diag.obj X) n) := by
  refine ⟨fun σ => σ.property ⟨σ.val, ?_⟩⟩
  change ((TopCat.toSSet.map (𝟙 X)).app _) σ.val = σ.val
  rfl
-- The complementary simplex contributes its actual generator modulo the subspace chains.
example (P : TopPair) (G : AddCommGrpCat) (n : ℕ) (σ : relativeSimplexIndex P n) :
    Sigma.ι _ σ ≫ (relativeSingularChainComplementIso P G n).hom =
      (TopCat.toSSet.obj P.fst).ιChainComplex σ.val ≫ (relativeSingularChainQuotient _ G P).f n :=
  relativeSingularChainComplementIso_ι P G n σ

-- The cover theorem needs neither set to be open. Its map points from (ℝ,A) to (B,A∩B).
example (n : ℕ) :
    let X := TopCat.of ℝ
    let A : Set X := Iic 1
    let B : Set X := Ici 0
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{0}
    IsIso (homologyMap ((homCochainComplexFunctor _ (AddCommGrpCat.of (ZMod 4))).map
      (K.map (excisionTopPairHom X A B)).op) n) := by
  apply isIso_relativeSingularCohomology_excision
  intro x _
  change x ∈ interior (Iic (1 : ℝ)) ∪ interior (Ici (0 : ℝ))
  rw [interior_Iic, interior_Ici]
  exact (lt_or_ge x 1).imp_right fun hx => lt_of_lt_of_le zero_lt_one hx

-- A genuine deletion in degree zero: excise the false point, which is clopen in Bool.
example (G : AddCommGrpCat.{0}) :
    let X := TopCat.of Bool
    let A : Set X := {false}
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{0}
    IsIso (homologyMap ((homCochainComplexFunctor _ G).map
      (K.map (excisionTopPairHom X A Aᶜ)).op) 0) := by
  apply isIso_relativeSingularCohomology_excision_compl
  change closure ({false} : Set Bool) ⊆ interior ({false} : Set Bool)
  rw [isClosed_singleton.closure_eq, (isOpen_discrete _).interior_eq]

-- Changing coefficients by reduction modulo five commutes with excision.
example (X : TopCat.{0}) (A B : Set X) (h : univ ⊆ interior A ∪ interior B) (n : ℕ) :
    let K := relativeSingularChainFunctor _ singularIntegralCoefficients.{0}
    let H := fun P => homCochainComplexHomologyFunctor _ (K.obj P) n
    let u : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 5) :=
      AddCommGrpCat.ofHom (Int.castAddHom (ZMod 5))
    let e := relativeSingularCohomologyExcisionNatIso X A B h n
    (H (excisionTargetPair X A)).map u ≫ e.hom.app (AddCommGrpCat.of (ZMod 5)) =
      e.hom.app (AddCommGrpCat.of ℤ) ≫ (H (excisionSourcePair X A B)).map u := by
  intro K H u e
  exact e.hom.naturality u
