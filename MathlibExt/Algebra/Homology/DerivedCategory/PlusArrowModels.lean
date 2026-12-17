/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.ArrowImageReflection
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Original cochain representatives of bounded-below derived arrows

The full homotopy quotient and the native derived arrow localization give an
actual original cochain arrow for every bounded-below derived morphism. The
endpoint isomorphisms retain that original morphism through their commutative
square. Each original complex has its own lower bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC wC

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    [HasDerivedCategory.{wC} C]

/-- **Essential surjectivity on original derived arrows.**

For abelian \(C\) with its fixed derived category, the original localization
\(Q:\mathrm{Ch}^+(C)\to D^+(C)\) has essentially surjective arrow functor
\(Q^\to:\mathrm{Arr}(\mathrm{Ch}^+(C))\to\mathrm{Arr}(D^+(C))\).

Source: derived here.
-/
theorem Q_mapArrow_essSurj :
    (Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C).mapArrow.EssSurj := by
  haveI :
      ((HomotopyCategory.Plus.quotient C ⋙
        (Qh : HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C)).mapArrow).EssSurj :=
    Functor.essSurj_of_iso
      (Functor.mapArrowCompIso (HomotopyCategory.Plus.quotient C)
        (Qh : HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C))
  exact Functor.essSurj_of_iso
    ((Functor.mapArrowFunctor (CochainComplex.Plus C) (DerivedCategory.Plus C)).mapIso
      (quotientCompQhIso C))

/-- **Original cochain arrow of a derived morphism.**

For \(A\in\mathrm{Arr}(D^+(C))\), choose its native original representative
\(a\in\mathrm{Arr}(\mathrm{Ch}^+(C))\), so that \(Q(a)\simeq A\).

Source: derived here.
-/
def QArrowModel (A : Arrow (DerivedCategory.Plus C)) :
    Arrow (CochainComplex.Plus C) :=
  letI := Q_mapArrow_essSurj (C := C)
  (Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C).mapArrow.objPreimage A

/-- **Original arrow comparison.**

For the native original representative \(a=\mathrm{QArrowModel}(A)\), let
\(e_A:Q^\to(a)\simeq A\) be the original arrow comparison.

Source: derived here.
-/
def QArrowModelIso (A : Arrow (DerivedCategory.Plus C)) :
    (Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C).mapArrow.obj (QArrowModel A) ≅ A :=
  letI := Q_mapArrow_essSurj (C := C)
  (Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C).mapArrow.objObjPreimageIso A

/-- **Source endpoint of an original arrow.**

For \(a=\mathrm{QArrowModel}(A)\), the source endpoint comparison is
\(e_A^L:Q(a_L)\simeq A_L\).

Source: derived here.
-/
def QArrowSourceIso (A : Arrow (DerivedCategory.Plus C)) :
    Q.obj (QArrowModel A).left ≅ A.left :=
  (Arrow.leftFunc : Arrow (DerivedCategory.Plus C) ⥤ DerivedCategory.Plus C).mapIso
    (QArrowModelIso A)

/-- **Target endpoint of an original arrow.**

For \(a=\mathrm{QArrowModel}(A)\), the target endpoint comparison is
\(e_A^R:Q(a_R)\simeq A_R\).

Source: derived here.
-/
def QArrowTargetIso (A : Arrow (DerivedCategory.Plus C)) :
    Q.obj (QArrowModel A).right ≅ A.right :=
  (Arrow.rightFunc : Arrow (DerivedCategory.Plus C) ⥤ DerivedCategory.Plus C).mapIso
    (QArrowModelIso A)

/-- **Forward source endpoint map.**

The forward source component of \(e_A\) is
\((e_A^L)_{\mathrm{hom}}=(e_A)_{\mathrm{hom},L}\).

Source: derived here.
-/
@[simp]
theorem QArrowSourceIso_hom (A : Arrow (DerivedCategory.Plus C)) :
    (QArrowSourceIso A).hom = (QArrowModelIso A).hom.left :=
  rfl

/-- **Forward target endpoint map.**

The forward target component of \(e_A\) is
\((e_A^R)_{\mathrm{hom}}=(e_A)_{\mathrm{hom},R}\).

Source: derived here.
-/
@[simp]
theorem QArrowTargetIso_hom (A : Arrow (DerivedCategory.Plus C)) :
    (QArrowTargetIso A).hom = (QArrowModelIso A).hom.right :=
  rfl

/-- **Original derived arrow square.**

For \(a=\mathrm{QArrowModel}(A)\), the actual comparison satisfies
\(A\circ e_A^L=e_A^R\circ Q(a)\).

Source: derived here.
-/
theorem QArrowModelIso_w (A : Arrow (DerivedCategory.Plus C)) :
    (QArrowModelIso A).hom.left ≫ A.hom =
      Q.map (QArrowModel A).hom ≫ (QArrowModelIso A).hom.right :=
  (QArrowModelIso A).hom.w

/-- **Inverse derived arrow square.**

The inverse original comparison satisfies
\(Q(a)\circ(e_A^L)^{-1}=(e_A^R)^{-1}\circ A\).

Source: derived here.
-/
theorem QArrowModelIso_inv_w (A : Arrow (DerivedCategory.Plus C)) :
    (QArrowModelIso A).inv.left ≫ Q.map (QArrowModel A).hom =
      A.hom ≫ (QArrowModelIso A).inv.right :=
  (QArrowModelIso A).inv.w

/-- **Isomorphisms of original localized cochain maps.**

For an original map \(f:X\to Y\) of bounded-below complexes,
\(Q(f)\in\mathrm{Iso}\iff f\in\mathrm{QI}\).

Source: derived here.
-/
theorem isIso_Q_map_iff_quasiIso {X Y : CochainComplex.Plus C} (f : X ⟶ Y) :
    IsIso (Q.map f) ↔ QuasiIso f.hom := by
  rw [← isIso_iff_of_reflects_iso (Q.map f)
    (ι : DerivedCategory.Plus C ⥤ DerivedCategory C)]
  change IsIso ((Q ⋙ ι).map f) ↔ QuasiIso f.hom
  rw [NatIso.isIso_map_iff (QCompιIso C) f]
  change IsIso (DerivedCategory.Q.map f.hom) ↔ QuasiIso f.hom
  exact DerivedCategory.isIso_Q_map_iff_quasiIso f.hom

end DerivedCategory.Plus
