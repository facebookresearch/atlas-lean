/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovOrdinaryE2CoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckPostnikov

/-!
# The ordinary Grothendieck second-page coefficient square

The same original Postnikov sequence of \(R^+F(X[0])\) has a
coefficient map induced by \(G\to G'\). Its ordinary second-page
reader intertwines this map with \(R^p\tau_{R^qF(X)}\).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  (F : C ⥤ D) [F.Additive] {G G' : D ⥤ A} [G.Additive] [G'.Additive]

/-- **Ordinary Grothendieck second-page coefficient square.** The
actual map of the original second page is \(R^p\tau\) on
\(R^qF(X)\), under its existing ordinary reader.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_coefficient_naturality
    (τ : G ⟶ G') (X : C) (p q : ℕ) :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ
        ((nativeGrothendieckPostnikovInputFunctor F).obj X)).hom 2 (by decide)).f
        ((p : ℤ), (q : ℤ)) ≫ (nativeGrothendieckPostnikovE2Iso F G' X p q).hom =
      (nativeGrothendieckPostnikovE2Iso F G X p q).hom ≫
        (τ.rightDerived p).app ((F.rightDerived q).obj X) := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let e := (F.rightDerivedFunctorPlusSingleIso q).app X
  have h₀ := nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient_naturality τ Y p (q : ℤ)
  have h₁ := (τ.rightDerived p).naturality e.hom
  change ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ Y).hom 2 (by decide)).f
      ((p : ℤ), (q : ℤ)) ≫
      ((G'.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
        (G'.rightDerived p).map e.hom) =
    ((G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
      (G.rightDerived p).map e.hom) ≫ (τ.rightDerived p).app ((F.rightDerived q).obj X)
  calc
    _ = (((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ Y).hom 2
        (by decide)).f ((p : ℤ), (q : ℤ)) ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom) ≫
        (G'.rightDerived p).map e.hom := by simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
        (τ.rightDerived p).app ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).obj Y)) ≫
        (G'.rightDerived p).map e.hom := by rw [h₀]
    _ = (G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
        ((τ.rightDerived p).app ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).obj Y) ≫
          (G'.rightDerived p).map e.hom) := by simp only [Category.assoc]
    _ = _ := by rw [← h₁]; simp only [Category.assoc]

/-- **Inverse ordinary second-page coefficient square.** The
ordinary reader's inverse carries \(R^p\tau_{R^qF(X)}\) back to
the coefficient map of the same native second page.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_inv_coefficient_naturality
    (τ : G ⟶ G') (X : C) (p q : ℕ) :
    (τ.rightDerived p).app ((F.rightDerived q).obj X) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X p q).inv =
      (nativeGrothendieckPostnikovE2Iso F G X p q).inv ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ
          ((nativeGrothendieckPostnikovInputFunctor F).obj X)).hom 2 (by decide)).f
          ((p : ℤ), (q : ℤ)) := by
  have h := nativeGrothendieckPostnikovE2Iso_coefficient_naturality F τ X p q
  have ht := congrArg
    (fun f => (nativeGrothendieckPostnikovE2Iso F G X p q).inv ≫ f ≫
      (nativeGrothendieckPostnikovE2Iso F G' X p q).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using ht.symm

end CategoryTheory.Functor
