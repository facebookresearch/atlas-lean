/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExactFunctorHomologySequenceBoundary
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Coefficient maps and actual sequence maps retain the exact boundary chart

Every additive coefficient transformation gives an actual map of the two
mapped short exact sequences. Native boundary naturality and the exact
comparison retain the original coefficient on ordinary homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex.HomologySequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F G : C ⥤ D) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- **Actual mapped sequence of an arbitrary coefficient transformation.**

For \(\eta:F\to G\), the native component transformation of complexes gives
an actual map \(F_cS\to G_cS\) of the two mapped short exact sequences.

Source: derived here.
-/
def exactFunctorCoefficientSequenceMap (η : F ⟶ G) :
    S.map (F.mapHomologicalComplex c) ⟶ S.map (G.mapHomologicalComplex c) :=
  S.mapNatTrans (NatTrans.mapHomologicalComplex η c)

/-- **Actual coefficient boundary naturality in the mapped sequences.**

For \(\eta:F\to G\) and \(c(i,j)\), native boundaries satisfy
\[
H_j(\eta_{K_1})\circ\delta_{F_cS}
=\delta_{G_cS}\circ H_i(\eta_{K_3}).
\]

Source: derived here.
-/
@[reassoc]
theorem exactFunctorCoefficientSequenceMap_δ (η : F ⟶ G)
    (i j : I) (hij : c.Rel i j) :
    (exactFunctorShortExact F hS).δ i j hij ≫
        homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₁) j =
      homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₃) i ≫
        (exactFunctorShortExact G hS).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (exactFunctorCoefficientSequenceMap F G η)
    (exactFunctorShortExact F hS) (exactFunctorShortExact G hS) i j hij

/-- **Original coefficient map in homology coordinates of the native boundary.**

For \(\eta:F\to G\), the target exact chart retains the original coefficient:
\[
\epsilon^G_j(K_1)\circ H_j(\eta_{K_1})\circ\delta_{F_cS}
=\eta_{H_jK_1}\circ F(\delta_S)\circ\epsilon^F_i(K_3).
\]

Source: derived here.
-/
theorem exactFunctorCoefficientSequenceMap_δ_original (η : F ⟶ G)
    (i j : I) (hij : c.Rel i j) :
    (exactFunctorShortExact F hS).δ i j hij ≫
      homologyMap ((NatTrans.mapHomologicalComplex η c).app S.X₁) j ≫
      (CategoryTheory.Functor.complexHomologyFunctorIso G c j).hom.app S.X₁ =
    (CategoryTheory.Functor.complexHomologyFunctorIso F c i).hom.app S.X₃ ≫
      F.map (hS.δ i j hij) ≫ η.app (S.X₁.homology j) := by
  have hη := CategoryTheory.Functor.complexHomologyFunctorIso_coefficient_map
    F c j η S.X₁
  rw [hη]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [exactFunctor_δ_assoc]

/-- **Original coefficient transformation commutes with the original boundary.**

For every \(\eta:F\to G\),
\(\eta_{H_jK_1}\circ F(\delta_S)=G(\delta_S)\circ\eta_{H_iK_3}\).

Source: derived here.
-/
theorem exactFunctorCoefficient_original_δ (η : F ⟶ G)
    (i j : I) (hij : c.Rel i j) :
    F.map (hS.δ i j hij) ≫ η.app (S.X₁.homology j) =
      η.app (S.X₃.homology i) ≫ G.map (hS.δ i j hij) :=
  η.naturality (hS.δ i j hij)

end HomologicalComplex.HomologySequence
