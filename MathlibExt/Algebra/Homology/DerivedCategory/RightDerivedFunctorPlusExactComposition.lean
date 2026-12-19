/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Composition of exact bounded right-derived functors

The comparison is Mathlib's canonical composition morphism for right-derived
functors. Exactness makes its three original unit components isomorphisms on
every cochain complex. Essential surjectivity of the native localization then
makes the comparison an isomorphism on every bounded derived object.

The comparison retains its defining unit square and all original derived
morphisms. It does not select a strict lift of a derived morphism or a second
injective replacement. Finite-limit and finite-colimit preservation supply
the native homology-preservation instances for the two functors and their
composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE wC wD wE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
    [HasDerivedCategory.{wD} D]
    {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Termwise cochain composition.**

For abelian \(C,D,E\) and additive \(F:C\to D\), \(G:D\to E\), write \(F_*,G_*\) for their induced
bounded-below cochain functors.

\[
G_*\circ F_* \simeq (G\circ F)_*.
\]

Source: derived here.
-/
def mapCochainComplexPlusCompositionIso :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅
      (F ⋙ G).mapCochainComplexPlus := Iso.refl _

/-- **Native derived composition morphism.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
\chi_{F,G}:R^+(G\circ F)\longrightarrow RG\circ RF.
\]

Source: derived here.
-/
def rightDerivedFunctorPlusExactCompositionHom :
    (F ⋙ G).rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  natTransOfIsRightDerivedFunctorComp (mapCochainComplexPlusCompositionIso F G)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit

/-- **Original composition unit square.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
\chi_{F,G}(Q_CA)\circ\eta_{G\circ F}(A)=RG(\eta_F(A))\circ\eta_G(F_*A).
\]

Let \(A\in\mathrm{Ch}^+(C)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactCompositionHom_unit_app
    (A : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app A ≫
        (rightDerivedFunctorPlusExactCompositionHom F G).app
          (DerivedCategory.Plus.Q.obj A) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj A) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app A) := by
  simpa only [mapCochainComplexPlusCompositionIso, rightDerivedFunctorPlusExactCompositionHom,
    Iso.refl_inv, NatTrans.id_app, Functor.map_id, Category.id_comp] using
    comp_natTransOfIsRightDerivedFunctorComp_app
      (mapCochainComplexPlusCompositionIso F G)
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
      G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit A

/-- **Exact composition on original localizations.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
\chi_{F,G}(Q_CA)\in\operatorname{Iso}.
\]

Let \(A\in\mathrm{Ch}^+(C)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactCompositionHom_isIso_app_Q
    (A : CochainComplex.Plus C) :
    IsIso ((rightDerivedFunctorPlusExactCompositionHom F G).app
      (DerivedCategory.Plus.Q.obj A)) := by
  letI : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app A) :=
    rightDerivedFunctorPlusUnit_isIso_of_preservesHomology (F ⋙ G) A
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app A) :=
    rightDerivedFunctorPlusUnit_isIso_of_preservesHomology F A
  letI : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj A)) :=
    rightDerivedFunctorPlusUnit_isIso_of_preservesHomology G _
  exact IsIso.of_isIso_fac_left
    (rightDerivedFunctorPlusExactCompositionHom_unit_app F G A)

/-- **Exact composition on derived objects.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
\chi_{F,G}(K)\in\operatorname{Iso}\quad(K\in D^+(C)).
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactCompositionHom_isIso_app
    (K : DerivedCategory.Plus C) :
    IsIso ((rightDerivedFunctorPlusExactCompositionHom F G).app K) := by
  let A := DerivedCategory.Plus.Q.objPreimage K
  let e := DerivedCategory.Plus.Q.objObjPreimageIso K
  letI : IsIso ((rightDerivedFunctorPlusExactCompositionHom F G).app
      (DerivedCategory.Plus.Q.obj A)) :=
    rightDerivedFunctorPlusExactCompositionHom_isIso_app_Q F G A
  have h := (rightDerivedFunctorPlusExactCompositionHom F G).naturality e.hom
  letI : IsIso ((F ⋙ G).rightDerivedFunctorPlus.map e.hom ≫
      (rightDerivedFunctorPlusExactCompositionHom F G).app K) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left ((F ⋙ G).rightDerivedFunctorPlus.map e.hom)
    ((rightDerivedFunctorPlusExactCompositionHom F G).app K)

/-- **Canonical exact derived composition.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
R^+(G\circ F)\simeq RG\circ RF.
\]

Source: derived here.
-/
def rightDerivedFunctorPlusExactCompositionIso :
    (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  letI : IsIso (rightDerivedFunctorPlusExactCompositionHom F G) :=
    (NatTrans.isIso_iff_isIso_app _).mpr
      (rightDerivedFunctorPlusExactCompositionHom_isIso_app F G)
  exact asIso (rightDerivedFunctorPlusExactCompositionHom F G)

/-- **Original universal composition map.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
(\operatorname{ExactCompositionIso}_{F,G})_{\rm hom}=\chi_{F,G}.
\]

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactCompositionIso_hom :
    (rightDerivedFunctorPlusExactCompositionIso F G).hom =
      rightDerivedFunctorPlusExactCompositionHom F G := rfl

/-- **Derived composition naturality.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
\chi_{F,G}(L)\circ R^+(G\circ F)(f)=RG(RF(f))\circ\chi_{F,G}(K).
\]

Let \(f:K\to L\) in \(D^+(C)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactCompositionIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (F ⋙ G).rightDerivedFunctorPlus.map f ≫
        (rightDerivedFunctorPlusExactCompositionIso F G).hom.app L =
      (rightDerivedFunctorPlusExactCompositionIso F G).hom.app K ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlus.map f) :=
  (rightDerivedFunctorPlusExactCompositionIso F G).hom.naturality f

/-- **Inverse derived composition naturality.**

Let \(C,D,E\) be abelian with fixed bounded-below derived categories and enough injectives in
\(C,D\).
Let \(F:C\to D\), \(G:D\to E\) be additive and preserve finite limits and finite colimits. Write
\(RF=R^+F\), \(RG=R^+G\), and \(\chi_{F,G}:R^+(G\circ F)\to RG\circ RF\) for the native
composition morphism.

\[
\chi_{F,G}(L)^{-1}\circ RG(RF(f))=R^+(G\circ F)(f)\circ\chi_{F,G}(K)^{-1}.
\]

Let \(f:K\to L\) in \(D^+(C)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactCompositionIso_inv_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlus.map f) ≫
        (rightDerivedFunctorPlusExactCompositionIso F G).inv.app L =
      (rightDerivedFunctorPlusExactCompositionIso F G).inv.app K ≫
        (F ⋙ G).rightDerivedFunctorPlus.map f :=
  (rightDerivedFunctorPlusExactCompositionIso F G).inv.naturality f

end CategoryTheory.Functor
