/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactHomology
public import MathlibExt.Algebra.Homology.MappingConeFunctor

/-!
# Exact right-derived models of original bounded mapping cones

The exact unit computes the right-derived value of the original mapping cone.
The native additive-functor mapping-cone comparison then identifies its
mapped model with the cone of the actual mapped arrow. The comparison retains
the original right inclusion. No cone model or comparison isomorphism is
supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CochainComplex.Plus

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]

/-- **Right inclusion into a bounded cone.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a bounded-below
cochain map and \(T(a)=\operatorname{Cone}(a)\). Write \(r_a:Y\to T(a)\) for its native right
inclusion and \(i_a^-\) for the lower term inclusion.

\[
r_a:Y\longrightarrow T(a),\qquad (r_a)^n=i_a^-.
\]

Source: derived here.
-/
def mappingConeRightInclusion (A : Arrow (CochainComplex.Plus C)) :
    A.right ⟶ (CochainComplex.mappingConePlusArrowFunctor C).obj A :=
  ObjectProperty.homMk (CochainComplex.mappingCone.inr A.hom.hom)

/-- **Underlying cochain map of the right inclusion.**

For a preadditive category \(C\) with binary biproducts, let \(a:X\to Y\) be a bounded-below
cochain map and \(T(a)=\operatorname{Cone}(a)\). Write \(r_a:Y\to T(a)\) for its native right
inclusion and \(i_a^-\) for the lower term inclusion.

\[
\operatorname{underlying}(r_a)=\operatorname{Cone.inr}(a).
\]

Source: derived here.
-/
@[simp]
theorem mappingConeRightInclusion_hom (A : Arrow (CochainComplex.Plus C)) :
    (mappingConeRightInclusion A).hom = CochainComplex.mappingCone.inr A.hom.hom := rfl

end CochainComplex.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Exact derived model of a bounded cone.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
\kappa_F(a):RF(Q_CT(a))\simeq Q_D(F_*T(a)).
\]

Source: derived here.
-/
def rightDerivedFunctorPlusExactConeIso (A : Arrow (CochainComplex.Plus C)) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((CochainComplex.mappingConePlusArrowFunctor C).obj A)) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj
        ((CochainComplex.mappingConePlusArrowFunctor C).obj A)) :=
  ((rightDerivedFunctorPlusExactIso F).app
    ((CochainComplex.mappingConePlusArrowFunctor C).obj A)).symm

/-- **Naturality of the exact cone model.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
\kappa_F(b)\circ RF(Q_CT(\alpha))=Q_D(F_*T(\alpha))\circ\kappa_F(a)\quad(\alpha:a\to b).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactConeIso_naturality
    {A B : Arrow (CochainComplex.Plus C)} (α : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((CochainComplex.mappingConePlusArrowFunctor C).map α)) ≫
        (rightDerivedFunctorPlusExactConeIso F B).hom =
      (rightDerivedFunctorPlusExactConeIso F A).hom ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map
          ((CochainComplex.mappingConePlusArrowFunctor C).map α)) :=
  rightDerivedFunctorPlusExactIso_naturality F _ _
    ((CochainComplex.mappingConePlusArrowFunctor C).map α)

/-- **Additive comparison for a bounded cone.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
c_F(a):F_*T(a)\simeq T(F_*a).
\]

Source: derived here.
-/
def mapBoundedMappingConeIso (A : Arrow (CochainComplex.Plus C)) :
    F.mapCochainComplexPlus.obj ((CochainComplex.mappingConePlusArrowFunctor C).obj A) ≅
      (CochainComplex.mappingConePlusArrowFunctor D).obj (F.mapCochainComplexPlus.mapArrow.obj A) :=
  ObjectProperty.isoMk _ (CochainComplex.mappingCone.mapHomologicalComplexIso A.hom.hom F)

/-- **Derived cone of the mapped original arrow.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
\lambda_F(a):RF(Q_CT(a))\simeq Q_DT(F_*a),\qquad\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a).
\]

Source: derived here.
-/
def rightDerivedFunctorPlusExactMappedConeIso (A : Arrow (CochainComplex.Plus C)) :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((CochainComplex.mappingConePlusArrowFunctor C).obj A)) ≅
      DerivedCategory.Plus.Q.obj ((CochainComplex.mappingConePlusArrowFunctor D).obj
        (F.mapCochainComplexPlus.mapArrow.obj A)) :=
  rightDerivedFunctorPlusExactConeIso F A ≪≫
    DerivedCategory.Plus.Q.mapIso (mapBoundedMappingConeIso F A)

/-- **Mapped cone comparison and the original unit.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
\eta_F(T(a))\circ Q_D(c_F(a)^{-1})\circ\lambda_F(a)=1_{RF(Q_CT(a))}.
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactMappedConeIso_hom_unit
    (A : Arrow (CochainComplex.Plus C)) :
    (rightDerivedFunctorPlusExactMappedConeIso F A).hom ≫
        DerivedCategory.Plus.Q.map (mapBoundedMappingConeIso F A).inv ≫
        F.rightDerivedFunctorPlusUnit.app
          ((CochainComplex.mappingConePlusArrowFunctor C).obj A) = 𝟙 _ := by
  simp only [rightDerivedFunctorPlusExactMappedConeIso, rightDerivedFunctorPlusExactConeIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, Functor.map_id, Category.id_comp]
  exact rightDerivedFunctorPlusExactIso_inv_app_unit F _

/-- **Additive cone comparison preserves the right inclusion.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
c_F(a)\circ F_*r_a=r_{F_*a}.
\]

Source: derived here.
-/
@[reassoc]
theorem mapBoundedMappingConeIso_right_inclusion
    (A : Arrow (CochainComplex.Plus C)) :
    F.mapCochainComplexPlus.map (CochainComplex.Plus.mappingConeRightInclusion A) ≫
        (mapBoundedMappingConeIso F A).hom =
      CochainComplex.Plus.mappingConeRightInclusion (F.mapCochainComplexPlus.mapArrow.obj A) := by
  apply ObjectProperty.hom_ext
  exact CochainComplex.mappingCone.map_inr A.hom.hom F

/-- **Derived cone comparison preserves the right inclusion.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
\lambda_F(a)\circ RF(Q_Cr_a)=Q_D(r_{F_*a})\circ\mu_F(Y).
\]

Here \(\mu_F(Y)=\eta_F(Y)^{-1}\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactMappedConeIso_right_inclusion
    (A : Arrow (CochainComplex.Plus C)) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (CochainComplex.Plus.mappingConeRightInclusion A)) ≫
        (rightDerivedFunctorPlusExactMappedConeIso F A).hom =
      (rightDerivedFunctorPlusExactIso F).inv.app A.right ≫
        DerivedCategory.Plus.Q.map (CochainComplex.Plus.mappingConeRightInclusion
          (F.mapCochainComplexPlus.mapArrow.obj A)) := by
  simp only [rightDerivedFunctorPlusExactMappedConeIso, rightDerivedFunctorPlusExactConeIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [rightDerivedFunctorPlusExactIso_naturality_assoc]
  simp only [← Functor.map_comp, mapBoundedMappingConeIso_right_inclusion]

/-- **Homology of the actual mapped cone.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
H_D^n(RF(Q_CT(a)))\simeq H_D^n(T(F_*a)).
\]

The right side is ordinary cochain homology of the native cone.

Source: derived here.
-/
def rightDerivedFunctorPlusExactMappedConeHomologyIso
    (A : Arrow (CochainComplex.Plus C)) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
          ((CochainComplex.mappingConePlusArrowFunctor C).obj A))) ≅
      ((CochainComplex.mappingConePlusArrowFunctor D).obj
        (F.mapCochainComplexPlus.mapArrow.obj A)).obj.homology n :=
  (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (rightDerivedFunctorPlusExactMappedConeIso F A) ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso
      ((DerivedCategory.Plus.QCompιIso D).app
        ((CochainComplex.mappingConePlusArrowFunctor D).obj
          (F.mapCochainComplexPlus.mapArrow.obj A))) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app
      ((CochainComplex.mappingConePlusArrowFunctor D).obj
        (F.mapCochainComplexPlus.mapArrow.obj A)).obj

/-- **Coefficient maps preserve the original cone model.**

Let \(C,D\) be abelian with enough injectives in \(C\), fixed bounded-below derived categories, and
additive homology-preserving coefficient functors. For \(a:X\to Y\) in \(\mathrm{Ch}^+(C)\), write
\(T(a)=\operatorname{Cone}(a)\), \(r_a:Y\to T(a)\), \(RF=R^+F\), and
\(\kappa_F(a)=\eta_F(T(a))^{-1}:RF(Q_CT(a))\simeq Q_D(F_*T(a))\). Let \(c_F(a):F_*T(a)\simeq
T(F_*a)\) be the native additive cone comparison and \(\lambda_F(a)=Q_D(c_F(a))\circ\kappa_F(a)\).

\[
\kappa_G(a)\circ R^+\tau(Q_CT(a))=Q_D(\tau_{T(a)})\circ\kappa_F(a)\quad(\tau:F\to G).
\]

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactConeIso_coefficient
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : Arrow (CochainComplex.Plus C)) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj
        ((CochainComplex.mappingConePlusArrowFunctor C).obj A)) ≫
        (rightDerivedFunctorPlusExactConeIso G A).hom =
      (rightDerivedFunctorPlusExactConeIso F A).hom ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app
          ((CochainComplex.mappingConePlusArrowFunctor C).obj A)) :=
  rightDerivedFunctorPlusExactIso_coefficient_naturality F τ _

end CategoryTheory.Functor
