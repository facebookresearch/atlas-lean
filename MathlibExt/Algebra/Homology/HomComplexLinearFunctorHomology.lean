/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexFullFunctor
public import MathlibExt.Algebra.Homology.HomComplexLinearFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Homology transport for fully faithful linear functors

Fullness and faithfulness make the existing native Hom-complex map an
isomorphism in every degree. This earns its whole-complex and homology
isomorphisms. The original native homology map is their forward map.
Neither exactness of the coefficient functor nor a comparison premise
is needed for these fully faithful statements.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u u' u'' v w

open CategoryTheory

namespace CochainComplex

variable (R : Type w) [Ring R]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]
  {W : Type u'} [Category.{v} W] [Preadditive W] [Linear R W]
  {C A : CochainComplex V ℤ}
  (Φ : V ⥤ W) [Φ.Additive] [Φ.Linear R] [Φ.Full] [Φ.Faithful]

/-- Fullness and faithfulness earn invertibility of the actual native Hom-complex map. -/
theorem linearHomComplexMapFunctor_isIso :
    IsIso (linearHomComplexMapFunctor R Φ (C := C) (A := A)) := by
  letI (n : ℤ) : IsIso ((linearHomComplexMapFunctor R Φ (C := C) (A := A)).f n) := by
    let e := LinearEquiv.ofBijective
      (HomComplex.Cochain.mapFunctorLinear R Φ n (C := C) (A := A))
      (HomComplex.Cochain.mapFunctor_bijective Φ (C := C) (A := A) (n := n))
    change IsIso e.toModuleIso.hom
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The isomorphism earned from the existing native Hom-complex map. -/
def linearHomComplexFunctorIso : linearHomComplex R C A ≅
    linearHomComplex R
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) := by
  letI := linearHomComplexMapFunctor_isIso R Φ (C := C) (A := A)
  exact asIso (linearHomComplexMapFunctor R Φ)

/-- Its forward map is the original native Hom-complex map. -/
@[simp]
theorem linearHomComplexFunctorIso_hom :
    (linearHomComplexFunctorIso R Φ (C := C) (A := A)).hom =
      linearHomComplexMapFunctor R Φ := rfl

/-- Full faithfulness earns the actual native homology comparison. -/
def linearHomComplexHomologyFunctorIso (n : ℤ) :
    (linearHomComplex R C A).homology n ≅
      (linearHomComplex R
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)).homology n :=
  HomologicalComplex.homologyMapIso (iso := linearHomComplexFunctorIso R Φ) (i := n)

/-- The homology isomorphism retains the original native homology map. -/
@[simp]
theorem linearHomComplexHomologyFunctorIso_hom (n : ℤ) :
    (linearHomComplexHomologyFunctorIso R Φ (C := C) (A := A) n).hom =
      HomologicalComplex.homologyMap (linearHomComplexMapFunctor R Φ) n := rfl

/-- The native cycle projection commutes with the earned homology isomorphism. -/
@[reassoc]
theorem linearHomComplexHomologyFunctorIso_homologyπ (n : ℤ) :
    (linearHomComplex R C A).homologyπ n ≫
      (linearHomComplexHomologyFunctorIso R Φ n).hom =
        HomologicalComplex.cyclesMap (linearHomComplexMapFunctor R Φ) n ≫
          (linearHomComplex R
            ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
            ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)).homologyπ n :=
  HomologicalComplex.homologyπ_naturality _ _

/-- Exactness of the original native Hom complex is reflected in each integer degree. -/
theorem linearHomComplexMapFunctor_exactAt_iff (n : ℤ) :
    (linearHomComplex R C A).ExactAt n ↔
      (linearHomComplex R
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)).ExactAt n := by
  letI := linearHomComplexMapFunctor_isIso R Φ (C := C) (A := A)
  exact exactAt_iff_of_quasiIsoAt (linearHomComplexMapFunctor R Φ) n

variable {U : Type u''} [Category.{v} U] [Preadditive U] [Linear R U]
  (Ψ : W ⥤ U) [Ψ.Additive] [Ψ.Linear R] [Ψ.Full] [Ψ.Faithful]

/-- Composition retains the native homology comparison without a supplied square. -/
theorem linearHomComplexHomologyFunctorIso_comp (n : ℤ) :
    linearHomComplexHomologyFunctorIso R (Φ ⋙ Ψ) (C := C) (A := A) n =
      linearHomComplexHomologyFunctorIso R Φ n ≪≫
        linearHomComplexHomologyFunctorIso R Ψ
          (C := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
          (A := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n := by
  apply Iso.ext
  simp only [linearHomComplexHomologyFunctorIso_hom, Iso.trans_hom]
  rw [linearHomComplexMapFunctor_comp, HomologicalComplex.homologyMap_comp]

end CochainComplex
