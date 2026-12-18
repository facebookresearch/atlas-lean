/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.LocalPostFunctorReadoutReflection
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowMorphismReadout
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Additive coefficient naturality and locally preserved homology comparisons

The actual native coefficient-arrow functor gives postfunctor transformation
naturality for arbitrary additive postfunctors. Local preservation is needed
only to identify their native homology comparison components. The two statements
retain the same actual original map and arbitrary transformation, with no
invertibility, global exactness or mapped-projectivity premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G H : D ⥤ E) [G.Additive] [H.Additive] (α : G ⟶ H)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **The actual postfunctor coefficient transformation square needs only additivity.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi:C\to D$,
actual $\tau:\Phi\to\Psi$, arbitrary additive $G,H:D\to E$, arbitrary
actual $\alpha:G\to H$, original $P$, integer $K$, $n\in\mathbb Z$ and $x$.
Then $r_{\tau G}(x);H^n((\Psi\alpha)_K)=\alpha_{\Phi P};r_{\tau H}(x)$.
The native right-whiskering, arrow-map and evaluation functors give the actual
coefficient-arrow morphism. The existing readout square proves the formula,
without any local/global preservation, projectivity or invertibility assumption.

Source: derived here. -/
lemma additivePostFunctorReadout_natTrans
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n =
      α.app (Φ.obj P) ≫
        coefficientHomologyReadout (Φ ⋙ H) (Ψ ⋙ H) (Functor.whiskerRight τ H) P K n x := by
  let F := ((Functor.whiskeringRight C D E) ⋙
    Functor.mapArrowFunctor (C ⥤ D) (C ⥤ E)) ⋙
    (evaluation (Arrow (C ⥤ D)) (Arrow (C ⥤ E))).obj (Arrow.mk τ)
  let s : Arrow.mk (Functor.whiskerRight τ G) ⟶ Arrow.mk (Functor.whiskerRight τ H) := F.map α
  have h := coefficientHomologyReadout_arrow_morphism (Φ ⋙ G) (Ψ ⋙ G) (Φ ⋙ H) (Ψ ⋙ H)
    (Functor.whiskerRight τ G) (Functor.whiskerRight τ H) s P K n x
  exact h

/-- **The actual native target-local homology comparisons retain coefficient-transformation naturality.**
For abelian $C,D,E$ with six independent worlds, additive $\Psi$, arbitrary
additive $G,H$, actual $\alpha:G\to H$, integer $K$ and $n\in\mathbb Z$,
assume native local kernel/boundary-cokernel preservation only at $\Psi K$ by
both postfunctors. With native $h_F=c_{F,\Psi K}^{-1};H^n(m_{\Psi,F})$,
$\alpha_{H^n(\Psi K)};h_H=h_G;H^n((\Psi\alpha)_K)$.
The existing native short-complex transformation homology formula proves this
actual local comparison, with no global exactness or desired square premise.

Source: derived here. -/
lemma localPostFunctorComparison_natTrans
    [G.PreservesLeftHomologyOf (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n)]
    [H.PreservesLeftHomologyOf (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n)] :
    α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ H)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n := by
  change α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) ≫
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
        HomologicalComplex.homologyMap
          (𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) =
    (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap
        (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) ≫
      ShortComplex.homologyMap ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapNatTrans α)
  simp only [HomologicalComplex.homologyMap_id, Category.comp_id]
  rw [ShortComplex.homologyMap_mapNatTrans, Iso.inv_hom_id_assoc]

end CochainComplex.HomComplex
