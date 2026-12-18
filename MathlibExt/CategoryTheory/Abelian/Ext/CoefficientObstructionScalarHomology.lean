/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionHomology

/-!
# Scalar and source coherence on actual coefficient complexes and homology

Original scalar restriction gives a native isomorphism between the two actual
module-valued complexes. Native homology maps that earned complex isomorphism.
This identifies homology of the two restricted complexes, without asserting
that restriction commutes with an independently chosen homology object.
The original source comparison square survives both operations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] {X Y : C} (r : Retract X Y)

/-- **Original scalar restriction gives an earned isomorphism of the actual coefficient complexes.**
For `χ:A→B`, original short complex `S` over `B`, and degree `m`,
\(Q_A^m(\operatorname{ResDiagram}_{\chi}S)
\cong\operatorname{ResModule}_{\chi}(Q_B^m(S))\) as native short complexes over `A`.
The three components are the actual original quotient-group identity charts.

Source: actual module scalar-restriction charts and original-map naturality.
-/
def scalarCoefficientComplexIso (χ : A →+* B)
    (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ) :
    (S.map (restrictFunctor χ)).map (coefficientFunctor r m) ≅
      (S.map (coefficientFunctor r m)).map (ModuleCat.restrictScalars χ) :=
  ShortComplex.isoMk (restrictModuleIso r χ S.X₁ m)
    (restrictModuleIso r χ S.X₂ m) (restrictModuleIso r χ S.X₃ m)
    (restrictModuleIso_naturality r χ S.f m).symm
    (restrictModuleIso_naturality r χ S.g m).symm

/-- **The earned scalar coefficient-complex charts are natural for original complex maps.**
For original `b:S→T` over `B`, both actual complex-map paths retain the three
original quotient representatives and their coefficient squares.

Source: actual scalar chart naturality at the original three component maps.
-/
def scalarCoefficientComplexNatIso (χ : A →+* B) (m : ℕ) :
    (restrictFunctor (C := C) χ).mapShortComplex ⋙
        (coefficientFunctor (A := A) r m).mapShortComplex ≅
      (coefficientFunctor (A := B) r m).mapShortComplex ⋙
        (ModuleCat.restrictScalars χ).mapShortComplex :=
  NatIso.ofComponents (fun S => scalarCoefficientComplexIso r χ S m) (fun b => by
    apply ShortComplex.Hom.ext
    · exact restrictModuleIso_naturality r χ b.τ₁ m
    · exact restrictModuleIso_naturality r χ b.τ₂ m
    · exact restrictModuleIso_naturality r χ b.τ₃ m)

/-- **Native homology maps the earned isomorphism of actual scalar-restricted complexes.**
For original `χ,S,m`, the two objects are the native `A`-module homologies of
\(Q_A^m(ResDiagram_{\chi}S)\) and \(ResModule_{\chi}(Q_B^m(S))\).
Their isomorphism is earned from the actual complex chart, with no flatness premise.

Source: native homology applied to the actual scalar coefficient-complex isomorphism.
-/
def scalarCoefficientHomologyIso (χ : A →+* B)
    (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ) :
    ((S.map (restrictFunctor χ)).map (coefficientFunctor r m)).homology ≅
      ((S.map (coefficientFunctor r m)).map (ModuleCat.restrictScalars χ)).homology :=
  (ShortComplex.homologyFunctor (ModuleCat.{w} A)).mapIso
    (scalarCoefficientComplexIso r χ S m)

/-- **The scalar homology comparison is the native map of the actual three-component chart.**
For original `χ,S,m`, its hom morphism is \(H(e_{\chi,S})\), using native homology
of the actual coefficient short-complex map.

Source: native functorial isomorphism transport on the earned scalar complex chart.
-/
theorem scalarCoefficientHomologyIso_hom (χ : A →+* B)
    (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ) :
    (scalarCoefficientHomologyIso r χ S m).hom =
      ShortComplex.homologyMap (scalarCoefficientComplexIso r χ S m).hom := rfl

variable {X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)

/-- **The original source comparison commutes with the actual scalar complex chart.**
For original `χ,S,m` and actual source retract arrow `a`, the source comparison
of the restricted coefficient diagram equals the restricted source comparison,
after the three original module charts.

Source: actual source/scalar module squares at the original complex objects.
-/
theorem source_scalarCoefficientComplex_square (χ : A →+* B)
    (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ) :
    (S.map (restrictFunctor χ)).mapNatTrans (sourceModuleTransformation a m) ≫
        (scalarCoefficientComplexIso a.left χ S m).hom =
      (scalarCoefficientComplexIso a.right χ S m).hom ≫
        (ModuleCat.restrictScalars χ).mapShortComplex.map
          (S.mapNatTrans (sourceModuleTransformation a m)) := by
  apply ShortComplex.Hom.ext
  · exact sourceModuleMap_restrict a χ S.X₁ m
  · exact sourceModuleMap_restrict a χ S.X₂ m
  · exact sourceModuleMap_restrict a χ S.X₃ m

/-- **Native homology retains the earned original source/scalar comparison square.**
For actual `a,χ,S,m`, the two maps between native homology modules of the original
restricted coefficient complexes agree. No arbitrary target comparison isomorphism
or exactness of scalar extension is supplied as input.

Source: native homology functor applied to the actual source/scalar complex square.
-/
theorem source_scalarCoefficientHomology_square (χ : A →+* B)
    (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ) :
    ShortComplex.homologyMap
        ((S.map (restrictFunctor χ)).mapNatTrans (sourceModuleTransformation a m)) ≫
        (scalarCoefficientHomologyIso a.left χ S m).hom =
      (scalarCoefficientHomologyIso a.right χ S m).hom ≫
        ShortComplex.homologyMap ((ModuleCat.restrictScalars χ).mapShortComplex.map
          (S.mapNatTrans (sourceModuleTransformation a m))) := by
  simpa only [Functor.map_comp] using
    (ShortComplex.homologyFunctor (ModuleCat.{w} A)).congr_map
      (source_scalarCoefficientComplex_square a χ S m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
