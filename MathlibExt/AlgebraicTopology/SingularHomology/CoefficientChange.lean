/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Rational singular homology in two coefficient categories

Singular homology with rational coefficients can be computed in `ModuleCat ℚ`, with coefficient
object `ModuleCat.of ℚ ℚ`, or in `AddCommGrpCat`, with coefficient object `AddCommGrpCat.of ℚ`.
The forgetful functor `ModuleCat ℚ ⥤ AddCommGrpCat` is exact and preserves coproducts, so it
carries singular chain complexes, relative chain complexes and their homology in the first setting
to those in the second (`SSet.chainComplexFunctorCompIso`). In particular homology vanishes in one
    setting
exactly when it vanishes in the other; we record the direction from abelian groups to rational
vector spaces for absolute and relative homology.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Limits

/-- **Coproduct-preserving functors and constant coproducts.** For a functor $F : C \to D$
preserving coproducts indexed by types and an object $R$ of $C$, the natural isomorphism
$\coprod_\alpha F(R) \cong F(\coprod_\alpha R)$ of functors of the index type $\alpha$, given by the
comparison maps. -/
noncomputable def sigmaConstCompIso {C D : Type*} [Category* C] [Category* D] [HasCoproducts.{0} C]
    [HasCoproducts.{0} D] (F : C ⥤ D) [∀ α : Type, PreservesColimitsOfShape (Discrete α) F]
    (R : C) : sigmaConst.obj (F.obj R) ≅ sigmaConst.obj R ⋙ F :=
  NatIso.ofComponents (fun α => asIso (sigmaComparison F (fun _ : α => R))) (by
    intro α β f
    apply Sigma.hom_ext
    intro a
    simp only [sigmaConst, Functor.comp_obj, Functor.comp_map, asIso_hom,
      ι_comp_sigmaComparison_assoc,
      ι_comp_sigmaComparison, ← F.map_comp, Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map']
    simp)

end CategoryTheory.Limits

namespace SSet

/-- **Change of coefficient category.** For an additive functor $F : C \to D$ preserving coproducts
indexed by types and $R \in C$, the chain complex of a simplicial set with coefficients in $F(R)$
is naturally isomorphic to $F$ applied to its chain complex with coefficients in $R$. -/
noncomputable def chainComplexFunctorCompIso {C D : Type*} [Category* C] [Category* D] [Preadditive
    C]
    [Preadditive D] [HasCoproducts.{0} C] [HasCoproducts.{0} D] (F : C ⥤ D) [F.Additive]
    [∀ α : Type, PreservesColimitsOfShape (Discrete α) F] (R : C) :
    (SSet.chainComplexFunctor D).obj (F.obj R) ≅
      (SSet.chainComplexFunctor C).obj R ⋙ F.mapHomologicalComplex _ :=
  Functor.isoWhiskerRight ((SimplicialObject.whiskering _ D).mapIso (Limits.sigmaConstCompIso F R))
      (AlgebraicTopology.alternatingFaceMapComplex D) ≪≫
    eqToIso (by
      change (SimplicialObject.whiskering _ D).obj (sigmaConst.obj R ⋙ F) ⋙
          AlgebraicTopology.alternatingFaceMapComplex D =
        (SimplicialObject.whiskering _ C).obj (sigmaConst.obj R) ⋙
          AlgebraicTopology.alternatingFaceMapComplex C ⋙ F.mapHomologicalComplex _
      rw [AlgebraicTopology.map_alternatingFaceMapComplex]
      rfl)

end SSet

namespace AlgebraicTopology

/-- **Rational relative homology from abelian-group coefficients.** If the relative singular
homology $H_n(X, A; \mathbb{Q})$ of a pair, computed with coefficients in the abelian group
$\mathbb{Q}$, vanishes, then so does the relative singular homology with coefficients in the
rational vector space $\mathbb{Q}$. -/
theorem isZero_relativeSingularHomology_of_isZero_addCommGrp (P : TopPair.{0}) (n : ℕ)
    (h : IsZero ((relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of ℚ) n).obj
      P)) :
    IsZero ((relativeSingularHomologyFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) n).obj P) := by
  let F := forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let f := ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj R).map P.map
  let fA := ((singularChainComplexFunctor AddCommGrpCat.{0}).obj (F.obj R)).map P.map
  let e := SSet.chainComplexFunctorCompIso F R
  have w : (F.mapHomologicalComplex _).map f ≫ (e.app (TopCat.toSSet.obj P.fst)).inv =
      (e.app (TopCat.toSSet.obj P.snd)).inv ≫ fA := by
    have := e.inv.naturality (TopCat.toSSet.map P.map)
    exact this
  let e1 : (F.mapHomologicalComplex _).obj (cokernel f) ≅ cokernel fA :=
    PreservesCokernel.iso (F.mapHomologicalComplex _) f ≪≫
      cokernel.mapIso _ _ (e.app (TopCat.toSSet.obj P.snd)).symm
        (e.app (TopCat.toSSet.obj P.fst)).symm w
  have hK : IsZero ((cokernel fA).homology n) := h
  have e2 : F.obj ((cokernel f).homology n) ≅ (cokernel fA).homology n :=
    (((cokernel f).sc n).mapHomologyIso F).symm ≪≫ HomologicalComplex.homologyMapIso e1 n
  have hF : IsZero (F.obj ((cokernel f).homology n)) := hK.of_iso e2
  change IsZero ((cokernel f).homology n)
  rw [IsZero.iff_id_eq_zero] at hF ⊢
  apply F.map_injective
  rw [F.map_id, hF, F.map_zero]

/-- **Rational homology from abelian-group coefficients.** If the singular homology $H_n(X;
\mathbb{Q})$ of a space, computed with coefficients in the abelian group $\mathbb{Q}$, vanishes,
then so does its singular homology with coefficients in the rational vector space $\mathbb{Q}$. -/
theorem isZero_singularHomology_of_isZero_addCommGrp (X : TopCat.{0}) (n : ℕ)
    (h : IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℚ)).obj X)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X) := by
  let F := forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj R).obj X
  let e := (SSet.chainComplexFunctorCompIso F R).app (TopCat.toSSet.obj X)
  have e2 : F.obj (K.homology n) ≅
      (((singularChainComplexFunctor AddCommGrpCat.{0}).obj (F.obj R)).obj X).homology n :=
    ((K.sc n).mapHomologyIso F).symm ≪≫ HomologicalComplex.homologyMapIso e.symm n
  have hF : IsZero (F.obj (K.homology n)) :=
    (h : IsZero (HomologicalComplex.homology _ n)).of_iso e2
  change IsZero (K.homology n)
  rw [IsZero.iff_id_eq_zero] at hF ⊢
  apply F.map_injective
  rw [F.map_id, hF, F.map_zero]

end AlgebraicTopology
