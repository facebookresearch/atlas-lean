/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact

/-!
# Original coefficient maps in exact right-derived computations

The original exact unit conjugates a derived coefficient map to the
localization of its actual cochain component. This retains composition,
addition, and subtraction of coefficient transformations. Zero detection
uses the localized cochain component; it does not equate a zero derived map
with a zero strict cochain map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]

/-- **Derived coefficient conjugation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
R\tau_{Q_CA}=\eta_G(A)\circ Q_D(\tau_A^\bullet)\circ\mu_F(A).
\]

Let \(A\in\mathrm{Ch}^+(C)\), \(\tau:F\to G\), and \(\tau_A^\bullet:F_*A\to G_*A\) be its original
cochain component.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_conjugation
    (τ : F ⟶ G) (A : CochainComplex.Plus C) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) ≫
        (rightDerivedFunctorPlusExactIso G).hom.app A := by
  calc
    _ = (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) ≫
        (rightDerivedFunctorPlusExactIso G).inv.app A) ≫
        (rightDerivedFunctorPlusExactIso G).hom.app A := by
      simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]
    _ = _ := by
      rw [rightDerivedFunctorPlusExactIso_coefficient_naturality]
      simp only [Category.assoc]

/-- **Original coefficient localization.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
Q_D(\tau_A^\bullet)=\mu_G(A)\circ R\tau_{Q_CA}\circ\eta_F(A).
\]

Let \(\tau:F\to G\) and \(A\in\mathrm{Ch}^+(C)\); \(\tau_A^\bullet\) is its original cochain
component.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_localization
    (τ : F ⟶ G) (A : CochainComplex.Plus C) :
    DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) =
      (rightDerivedFunctorPlusExactIso F).hom.app A ≫
        τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) ≫
        (rightDerivedFunctorPlusExactIso G).inv.app A := by
  rw [rightDerivedFunctorPlusExactIso_coefficient_naturality,
    ← Category.assoc, NatIso.hom_inv_id_app, Category.id_comp]

/-- **Localized coefficient zero criterion.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
R\tau_{Q_CA}=0\Longleftrightarrow Q_D(\tau_A^\bullet)=0.
\]

Let \(\tau:F\to G\), \(A\in\mathrm{Ch}^+(C)\), and \(\tau_A^\bullet:F_*A\to G_*A\). This compares
localized components, not zero strict cochain maps.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_eq_zero_iff
    (τ : F ⟶ G) (A : CochainComplex.Plus C) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) = 0 ↔
      DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) = 0 := by
  constructor
  · intro h
    rw [rightDerivedFunctorPlusExactIso_coefficient_localization, h]
    simp
  · intro h
    rw [rightDerivedFunctorPlusExactIso_coefficient_conjugation, h]
    simp

/-- **Coefficient composition conjugation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
R\sigma_{Q_CA}\circ R\tau_{Q_CA}=\eta_H(A)\circ
Q_D(\sigma_A^\bullet\circ\tau_A^\bullet)\circ\mu_F(A).
\]

Let \(\tau:F\to G\), \(\sigma:G\to H\), and \(A\in\mathrm{Ch}^+(C)\); superscript \(\bullet\)
denotes original cochain components.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_comp_conjugation
    (τ : F ⟶ G) (σ : G ⟶ H) (A : CochainComplex.Plus C) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) ≫
        σ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A ≫
          σ.mapCochainComplexPlus.app A) ≫
        (rightDerivedFunctorPlusExactIso H).hom.app A := by
  simpa only [NatTrans.rightDerivedFunctorPlus_comp,
    NatTrans.mapCochainComplexPlus_comp, NatTrans.comp_app] using
    rightDerivedFunctorPlusExactIso_coefficient_conjugation (τ ≫ σ) A

/-- **Additive coefficient conjugation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
R(\tau+\sigma)_{Q_CA}=\eta_G(A)\circ[Q_D(\tau_A^\bullet)+Q_D(\sigma_A^\bullet)]\circ\mu_F(A).
\]

Let \(\tau,\sigma:F\to G\) and \(A\in\mathrm{Ch}^+(C)\); superscript \(\bullet\) denotes original
cochain components.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_add_conjugation
    (τ σ : F ⟶ G) (A : CochainComplex.Plus C) :
    (τ + σ).rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        (DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) +
          DerivedCategory.Plus.Q.map (σ.mapCochainComplexPlus.app A)) ≫
        (rightDerivedFunctorPlusExactIso G).hom.app A := by
  simpa only [NatTrans.mapCochainComplexPlus_add, NatTrans.add_app, Functor.map_add] using
    rightDerivedFunctorPlusExactIso_coefficient_conjugation (τ + σ) A

/-- **Subtractive coefficient conjugation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
R(\tau-\sigma)_{Q_CA}=\eta_G(A)\circ[Q_D(\tau_A^\bullet)-Q_D(\sigma_A^\bullet)]\circ\mu_F(A).
\]

Let \(\tau,\sigma:F\to G\) and \(A\in\mathrm{Ch}^+(C)\); superscript \(\bullet\) denotes original
cochain components.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_sub_conjugation
    (τ σ : F ⟶ G) (A : CochainComplex.Plus C) :
    (τ - σ).rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        (DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) -
          DerivedCategory.Plus.Q.map (σ.mapCochainComplexPlus.app A)) ≫
        (rightDerivedFunctorPlusExactIso G).hom.app A := by
  have h : (τ - σ).mapCochainComplexPlus.app A =
      τ.mapCochainComplexPlus.app A - σ.mapCochainComplexPlus.app A := by
    ext n
    simp
  simpa only [h, Functor.map_sub] using
    rightDerivedFunctorPlusExactIso_coefficient_conjugation (τ - σ) A

/-- **Derived coefficient nilpotence.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
(\tau_A^\bullet)^2=0\Longrightarrow (R\tau_{Q_CA})^2=0.
\]

Let \(\tau:F\to F\), \(A\in\mathrm{Ch}^+(C)\), and \(\tau_A^\bullet\) be its original cochain
endomorphism.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactIso_coefficient_square_zero
    (τ : F ⟶ F) (A : CochainComplex.Plus C)
    (h : τ.mapCochainComplexPlus.app A ≫ τ.mapCochainComplexPlus.app A = 0) :
    τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) ≫
        τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A) = 0 := by
  rw [rightDerivedFunctorPlusExactIso_coefficient_comp_conjugation, h]
  simp

/-- **Coefficient conjugation naturality.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
Q_D(\tau_B^\bullet)\circ\mu_F(B)\circ RF(Q_Cf)=Q_D(G_*f)\circ Q_D(\tau_A^\bullet)\circ\mu_F(A).
\]

Let \(\tau:F\to G\), \(f:A\to B\) in \(\mathrm{Ch}^+(C)\); superscript \(\bullet\) denotes
original cochain components.

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactIso_coefficient_conjugation_naturality
    (τ : F ⟶ G) {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        (rightDerivedFunctorPlusExactIso F).inv.app B ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app B) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app A) ≫
        DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map f) := by
  rw [rightDerivedFunctorPlusExactIso_naturality_assoc]
  simp only [← Functor.map_comp]
  rw [τ.mapCochainComplexPlus.naturality f]

end CategoryTheory.Functor
