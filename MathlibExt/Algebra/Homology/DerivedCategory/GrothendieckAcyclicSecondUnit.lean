/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TermwiseAcyclicComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckCompositionMap

/-!
# The second derived unit on an acyclic coefficient resolution

For additive functors \(F : C \to D\) and \(G : D \to A\), suppose that \(G\) is
left exact and every \(F(J)\), with \(J\) injective, is \(G\)-acyclic. The
bounded below complex \(F(I_X)\) of the chosen injective resolution then has
an invertible second derived unit. The proof uses the termwise acyclic
replacement theorem and retains the chosen resolution and the native unit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ A) [G.Additive] [PreservesFiniteLimits G]

/-- **Acyclic homotopy unit.** For a bounded below complex \(K\) with
\(R^{p+1}G(K^q)=0\), the unit on its homotopy-class object is invertible.
The cochain and homotopy units differ by the canonical quotient Isos.

Source: derived here. -/
theorem isIso_rightDerivedFunctorPlusUnith_of_termwise_acyclic
    (K : HomotopyCategory.Plus D)
    (hK : ∀ (q : ℤ) (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (K.obj.as.X q))) :
    IsIso (G.rightDerivedFunctorPlusUnith.app K) := by
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  have hL : ∀ (q : ℤ) (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (L.obj.X q)) := hK
  have h := G.isIso_rightDerivedFunctorPlusUnit_of_termwise_acyclic L hL
  simpa only [G.rightDerivedFunctorPlusUnit_app, isIso_comp_left_iff,
    isIso_comp_right_iff] using h

/-- **Acyclic terms of the first resolution model.** If every mapped
injective object is \(G\)-acyclic, every degree of the chosen complex
\(F(I_X)\), including its zero extension, is \(G\)-acyclic.

Source: derived here. -/
theorem nativeGrothendieckFirstCoefficientModel_termwise_acyclic
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J)))
    (X : C) (q : ℤ) (p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj
      ((nativeGrothendieckFirstCoefficientModel F X).obj.as.X q)) := by
  change IsZero ((G.rightDerived (p + 1)).obj
    (F.obj ((injectiveResolution X).cochainComplex.X q)))
  exact hA ((injectiveResolution X).cochainComplex.X q) p

/-- **Invertible second unit.** The actual unit on \(F(I_X)\) is invertible
under source-injective acyclicity. No comparison or unit Iso is a premise.

Source: derived here. -/
theorem nativeGrothendieckSecondUnit_isIso
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J))) (X : C) :
    IsIso (G.rightDerivedFunctorPlusUnith.app
      (nativeGrothendieckFirstCoefficientModel F X)) :=
  G.isIso_rightDerivedFunctorPlusUnith_of_termwise_acyclic _
    (nativeGrothendieckFirstCoefficientModel_termwise_acyclic F G hA X)

/-- **Invertible cohomology of the second unit.** Ordinary degree \(n\)
cohomology preserves the earned Iso of the actual second unit.

Source: derived here. -/
theorem nativeGrothendieckSecondUnitModelMap_isIso
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J))) (X : C) (n : ℤ) :
    IsIso (nativeGrothendieckSecondUnitModelMap F G X n) := by
  letI := nativeGrothendieckSecondUnit_isIso F G hA X
  unfold nativeGrothendieckSecondUnitModelMap
  infer_instance

/-- **The second-unit Iso.** Its forward map is the native unit on the
chosen coefficient complex, read in ordinary degree \(n\) cohomology.

Source: derived here. -/
def nativeGrothendieckSecondUnitModelIso
    (hA : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J))) (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).obj
        (DerivedCategory.Plus.Qh.obj
          (G.mapHomotopyCategoryPlus.obj (nativeGrothendieckFirstCoefficientModel F X))) ≅
      (DerivedCategory.Plus.homologyFunctor A n).obj
        (G.rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Qh.obj (nativeGrothendieckFirstCoefficientModel F X))) := by
  letI := nativeGrothendieckSecondUnitModelMap_isIso F G hA X n
  exact asIso (nativeGrothendieckSecondUnitModelMap F G X n)

/-- **Second-unit source naturality.** The chosen resolution map for
\(f : X \to Y\) commutes with the native second unit before any target
comparison is applied.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckSecondUnitModelMap_naturality
    {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (DerivedCategory.Plus.Qh.map
          (G.mapHomotopyCategoryPlus.map
            ((RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus).map f))) ≫
        nativeGrothendieckSecondUnitModelMap F G Y n =
      nativeGrothendieckSecondUnitModelMap F G X n ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (G.rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Qh.map
              ((RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus).map f))) := by
  have h := G.rightDerivedFunctorPlusUnith.naturality
    ((RightDerivedFunctorPlusSingle.resPlus ⋙ F.mapHomotopyCategoryPlus).map f)
  simpa only [nativeGrothendieckSecondUnitModelMap, Functor.comp_map,
    Functor.map_comp] using congrArg (DerivedCategory.Plus.homologyFunctor A n).map h

omit [PreservesFiniteLimits G] in
/-- **Second-unit coefficient naturality.** A transformation
\(\tau:G\to G'\) commutes with the unit on the same \(F(I_X)\). The square
uses the native derived coefficient transformation and does not require
\(\tau\) to be invertible or either coefficient to be exact.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckSecondUnitModelMap_coefficient_naturality
    {G' : D ⥤ A} [G'.Additive] (τ : G ⟶ G') (X : C) (n : ℤ) :
    nativeGrothendieckSecondUnitModelMap F G X n ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (τ.rightDerivedFunctorPlus.app
            (DerivedCategory.Plus.Qh.obj (nativeGrothendieckFirstCoefficientModel F X))) =
      (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map
            (τ.mapHomotopyCategoryPlus.app (nativeGrothendieckFirstCoefficientModel F X))) ≫
        nativeGrothendieckSecondUnitModelMap F G' X n := by
  simpa only [nativeGrothendieckSecondUnitModelMap, Functor.map_comp] using
    congrArg (DerivedCategory.Plus.homologyFunctor A n).map
      (τ.rightDerivedFunctorPlus_fach_app (nativeGrothendieckFirstCoefficientModel F X))

end CategoryTheory.Functor
