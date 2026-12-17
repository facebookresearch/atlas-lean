/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact

/-!
# Original cochain morphisms in exact right-derived models

The native unit conjugates each original localized cochain map to the
localization of its actual mapped complex. This computes equality and zero
of derived maps, transports zero composites and nilpotent endomorphisms,
and retains integer coefficient actions. It does not reflect a zero
localized morphism to a zero strict cochain morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Original cochain map conjugation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_Cf)=\eta_F(B)\circ Q_D(F_*f)\circ\mu_F(A).
\]

Let \(f:A\to B\) in \(\mathrm{Ch}^+(C)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_conjugation
    {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) ≫
        (rightDerivedFunctorPlusExactIso F).hom.app B := by
  calc
    _ = (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        (rightDerivedFunctorPlusExactIso F).inv.app B) ≫
        (rightDerivedFunctorPlusExactIso F).hom.app B := by
      simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]
    _ = _ := by
      rw [rightDerivedFunctorPlusExactIso_naturality]
      simp only [Category.assoc]

/-- **Localized original map equality.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_Cf)=RF(Q_Cg)\Longleftrightarrow Q_D(F_*f)=Q_D(F_*g).
\]

Let \(f,g:A\to B\) in \(\mathrm{Ch}^+(C)\). The right side is equality after localization.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_eq_iff
    {A B : CochainComplex.Plus C} (f g : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) =
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map g) ↔
      DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) =
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map g) := by
  rw [rightDerivedFunctorPlusExactMap_conjugation,
    rightDerivedFunctorPlusExactMap_conjugation]
  constructor
  · intro h
    apply (cancel_mono ((rightDerivedFunctorPlusExactIso F).hom.app B)).mp
    apply (cancel_epi ((rightDerivedFunctorPlusExactIso F).inv.app A)).mp
    simpa only [Category.assoc] using h
  · intro h
    rw [h]

/-- **Localized original map zero criterion.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_Cf)=0\Longleftrightarrow Q_D(F_*f)=0.
\]

Let \(f:A\to B\) in \(\mathrm{Ch}^+(C)\). This does not reflect zero to the strict map \(F_*f\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_eq_zero_iff
    {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) = 0 ↔
      DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) = 0 := by
  constructor
  · intro h
    have h0 : F.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (0 : A ⟶ B)) = 0 := by
      rw [rightDerivedFunctorPlusExactMap_conjugation]
      simp
    have h' := (rightDerivedFunctorPlusExactMap_eq_iff F f 0).mp (h.trans h0.symm)
    simpa using h'
  · intro h
    rw [rightDerivedFunctorPlusExactMap_conjugation, h]
    simp

/-- **Original zero-composite transport.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
g\circ f=0\Longrightarrow RF(Q_Cg)\circ RF(Q_Cf)=0.
\]

Let \(f:A\to B\), \(g:B\to L\) in \(\mathrm{Ch}^+(C)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_comp_zero
    {A B C' : CochainComplex.Plus C} (f : A ⟶ B) (g : B ⟶ C') (h : f ≫ g = 0) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map g) = 0 := by
  have hF : F.mapCochainComplexPlus.map f ≫ F.mapCochainComplexPlus.map g = 0 := by
    rw [← Functor.map_comp, h, Functor.map_zero]
  have hQ : DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) ≫
      DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map g) = 0 := by
    rw [← Functor.map_comp, hF, Functor.map_zero]
  have he := NatIso.hom_inv_id_app (rightDerivedFunctorPlusExactIso F) B
  calc
    _ = (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f) ≫
          DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map g)) ≫
        (rightDerivedFunctorPlusExactIso F).hom.app C' := by
      rw [rightDerivedFunctorPlusExactMap_conjugation,
        rightDerivedFunctorPlusExactMap_conjugation]
      simp only [Category.assoc, reassoc_of% he]
    _ = 0 := by
      rw [hQ]
      simp

/-- **Original nilpotent-map transport.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
f^2=0\Longrightarrow RF(Q_Cf)^2=0.
\]

Let \(f:A\to A\) in \(\mathrm{Ch}^+(C)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_square_zero
    (A : CochainComplex.Plus C) (f : A ⟶ A) (h : f ≫ f = 0) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) = 0 :=
  rightDerivedFunctorPlusExactMap_comp_zero F f f h

/-- **Original integer-map conjugation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_C(af))=\eta_F(B)\circ[a\,Q_D(F_*f)]\circ\mu_F(A).
\]

Let \(f:A\to B\) in \(\mathrm{Ch}^+(C)\) and \(a\in\mathbb Z\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_zsmul_conjugation
    {A B : CochainComplex.Plus C} (f : A ⟶ B) (a : ℤ) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (a • f)) =
      (rightDerivedFunctorPlusExactIso F).inv.app A ≫
        (a • DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f)) ≫
        (rightDerivedFunctorPlusExactIso F).hom.app B := by
  simpa only [Functor.map_zsmul] using
    rightDerivedFunctorPlusExactMap_conjugation F (a • f)

/-- **Original integer-action transport.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_C(af))=a\,RF(Q_Cf).
\]

Let \(f:A\to B\) in \(\mathrm{Ch}^+(C)\) and \(a\in\mathbb Z\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactMap_zsmul
    {A B : CochainComplex.Plus C} (f : A ⟶ B) (a : ℤ) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (a • f)) =
      a • F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) := by
  rw [rightDerivedFunctorPlusExactMap_zsmul_conjugation,
    rightDerivedFunctorPlusExactMap_conjugation]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

end CategoryTheory.Functor
