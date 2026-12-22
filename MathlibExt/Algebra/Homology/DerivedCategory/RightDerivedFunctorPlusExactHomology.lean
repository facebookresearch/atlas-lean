/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact
public import MathlibExt.Algebra.Homology.ComplexHomologyFunctorComparison

/-!
# Natural original homology of an exact right-derived functor

The exact unit comparison computes derived homology as the functor applied
to original cochain homology. This file retains the original localization,
homology-factorization, and short-complex maps in both cochain and coefficient
naturality squares. The resulting natural isomorphism can be whiskered into
complex families without selecting their representatives or a common bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD uS vS

namespace CochainComplex.Plus

variable (C : Type uC) [Category.{vC} C] [Abelian C]

/-- **Original bounded cochain homology.**

For an abelian category \(C\), let \(\mathrm{Ch}^+(C)\) be the native subcategory of bounded-below
cochain complexes, and let \(n\in\mathbb Z\).

\[
A\longmapsto H_C^nA,\qquad f\longmapsto H_C^n(f).
\]

This is the native cochain homology functor restricted to \(\mathrm{Ch}^+(C)\).

Source: derived here.
-/
abbrev originalHomologyFunctor (n : ℤ) : CochainComplex.Plus C ⥤ C :=
  CochainComplex.Plus.ι C ⋙ homologyFunctor C (.up ℤ) n

end CochainComplex.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Naturality of exact derived homology.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
\rho_F^n(B)\circ H_D^n(RF(Q_Cf))=F(H_C^nf)\circ\rho_F^n(A).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactHomologyIso_naturality
    (n : ℤ) {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ≫
        (rightDerivedFunctorPlusExactHomologyIso F B n).hom =
      (rightDerivedFunctorPlusExactHomologyIso F A n).hom ≫
        F.map (homologyMap f.hom n) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let H' := DerivedCategory.homologyFunctor D n
  have hu := congrArg (fun t => H.map t)
    (rightDerivedFunctorPlusExactIso_naturality F A B f)
  simp only [Functor.map_comp] at hu
  have hq := congrArg (fun t => H'.map t)
    ((DerivedCategory.Plus.QCompιIso D).hom.naturality
      (F.mapCochainComplexPlus.map f))
  simp only [Functor.map_comp] at hq
  have hh := DerivedCategory.homologyFunctorFactors_hom_naturality
    ((F.mapHomologicalComplex (.up ℤ)).map f.hom) n
  have hc := complexHomologyFunctorIso_hom_naturality F (.up ℤ) n f.hom
  simp only [complexHomologyFunctorIso_hom_app] at hc
  simp only [rightDerivedFunctorPlusExactHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hq, reassoc_of% hh, hc]

/-- **Natural exact derived homology comparison.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
H_D^n\circ RF\circ Q_C\simeq F\circ H_C^n\quad\text{on }\mathrm{Ch}^+(C).
\]

Source: derived here.
-/
def rightDerivedFunctorPlusExactHomologyNatIso (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n ≅
      CochainComplex.Plus.originalHomologyFunctor C n ⋙ F :=
  NatIso.ofComponents (fun A => rightDerivedFunctorPlusExactHomologyIso F A n)
    (fun f => rightDerivedFunctorPlusExactHomologyIso_naturality F n f)

/-- **Forward homology comparison component.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
(\rho_F^n)_A=\rho_F^n(A).
\]

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactHomologyNatIso_hom_app
    (n : ℤ) (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactHomologyNatIso F n).hom.app A =
      (rightDerivedFunctorPlusExactHomologyIso F A n).hom := rfl

/-- **Inverse homology comparison component.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
((\rho_F^n)^{-1})_A=\rho_F^n(A)^{-1}.
\]

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactHomologyNatIso_inv_app
    (n : ℤ) (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactHomologyNatIso F n).inv.app A =
      (rightDerivedFunctorPlusExactHomologyIso F A n).inv := rfl

/-- **Inverse exact homology naturality.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
\rho_F^n(B)^{-1}\circ F(H_C^nf)=H_D^n(RF(Q_Cf))\circ\rho_F^n(A)^{-1}.
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactHomologyIso_inv_naturality
    (n : ℤ) {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    F.map (homologyMap f.hom n) ≫
        (rightDerivedFunctorPlusExactHomologyIso F B n).inv =
      (rightDerivedFunctorPlusExactHomologyIso F A n).inv ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) :=
  (rightDerivedFunctorPlusExactHomologyNatIso F n).inv.naturality f

/-- **Coefficient maps on exact derived homology.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
\rho_G^n(A)\circ H_D^n(R^+\tau(Q_CA))=\tau_{H_C^nA}\circ\rho_F^n(A)\quad(\tau:F\to G).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactHomologyIso_coefficient
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : CochainComplex.Plus C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A)) ≫
        (rightDerivedFunctorPlusExactHomologyIso G A n).hom =
      (rightDerivedFunctorPlusExactHomologyIso F A n).hom ≫
        τ.app (A.obj.homology n) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let H' := DerivedCategory.homologyFunctor D n
  have hu := congrArg (fun t => H.map t)
    (rightDerivedFunctorPlusExactIso_coefficient_naturality F τ A)
  simp only [Functor.map_comp] at hu
  have hq := congrArg (fun t => H'.map t)
    ((DerivedCategory.Plus.QCompιIso D).hom.naturality
      (τ.mapCochainComplexPlus.app A))
  simp only [Functor.map_comp] at hq
  have hh := DerivedCategory.homologyFunctorFactors_hom_naturality
    ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app A.obj) n
  have hc : homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app A.obj) n ≫
      ((A.obj.sc n).mapHomologyIso G).hom =
    ((A.obj.sc n).mapHomologyIso F).hom ≫ τ.app (A.obj.homology n) := by
    rw [ShortComplex.homologyMap_mapNatTrans (A.obj.sc n) τ]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [rightDerivedFunctorPlusExactHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hq, reassoc_of% hh, hc]

/-- **Original coefficient as a conjugated homology map.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
\tau_{H_C^nA}=\rho_G^n(A)\circ H_D^n(R^+\tau(Q_CA))\circ\rho_F^n(A)^{-1}.
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactHomologyIso_coefficient_inv
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : CochainComplex.Plus C) (n : ℤ) :
    τ.app (A.obj.homology n) =
      (rightDerivedFunctorPlusExactHomologyIso F A n).inv ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A)) ≫
        (rightDerivedFunctorPlusExactHomologyIso G A n).hom := by
  rw [rightDerivedFunctorPlusExactHomologyIso_coefficient,
    Iso.inv_hom_id_assoc]

/-- **Mixed cochain and coefficient homology square.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
\rho_G^n(B)\circ H_D^n(RG(Q_Cf))\circ
H_D^n(R^+\tau(Q_CA))=G(H_C^nf)\circ\tau_{H_C^nA}\circ\rho_F^n(A).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactHomologyIso_mixed_map
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    {A B : CochainComplex.Plus C} (f : A ⟶ B) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ≫
        (rightDerivedFunctorPlusExactHomologyIso G B n).hom =
      (rightDerivedFunctorPlusExactHomologyIso F A n).hom ≫
        τ.app (A.obj.homology n) ≫ G.map (homologyMap f.hom n) := by
  rw [rightDerivedFunctorPlusExactHomologyIso_naturality]
  rw [← Category.assoc, rightDerivedFunctorPlusExactHomologyIso_coefficient]
  simp only [Category.assoc]

/-- **Exact homology comparison for a diagram.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
H_D^n\circ RF\circ Q_C\circ A\simeq F\circ H_C^n\circ A.
\]

Each \(A_s\) is bounded below separately; no common lower bound is required.

Source: derived here.
-/
def rightDerivedFunctorPlusExactFamilyHomologyNatIso
    {S : Type uS} [Category.{vS} S] (A : S ⥤ CochainComplex.Plus C) (n : ℤ) :
    A ⋙ DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n ≅
      A ⋙ CochainComplex.Plus.originalHomologyFunctor C n ⋙ F :=
  Functor.isoWhiskerLeft A (rightDerivedFunctorPlusExactHomologyNatIso F n)

/-- **Family maps on exact derived homology.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. Write \(RF=R^+F\), \(Q_C\) for localization,
and \(\rho_F^n(A):H_D^n(RF(Q_CA))\simeq F(H_C^nA)\).

\[
\rho_F^n(B_s)\circ H_D^n(RF(Q_C\theta_s))=F(H_C^n\theta_s)\circ\rho_F^n(A_s)\quad(\theta:A\to B).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactFamilyHomologyNatIso_map
    {S : Type uS} [Category.{vS} S]
    {A B : S ⥤ CochainComplex.Plus C} (η : A ⟶ B) (s : S) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (η.app s))) ≫
        (rightDerivedFunctorPlusExactFamilyHomologyNatIso F B n).hom.app s =
      (rightDerivedFunctorPlusExactFamilyHomologyNatIso F A n).hom.app s ≫
        F.map (homologyMap (η.app s).hom n) :=
  rightDerivedFunctorPlusExactHomologyIso_naturality F n (η.app s)

end CategoryTheory.Functor
