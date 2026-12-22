/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyFunctor
public import MathlibExt.Algebra.Homology.HomComplexLinearFunctorHomology

/-!
# Native homotopy preimages and Hom-complex inverse components

The degree-minus-one cochain of a native homotopy commutes with its
functor map and native preimage. For a linear full and faithful functor,
the preimage cochain is the actual inverse component of the earned
Hom-complex isomorphism. Its original differential is the difference
of the original endpoint morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

open CategoryTheory

namespace CochainComplex.HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W]
  {C A : CochainComplex V ℤ} {f g : C ⟶ A}
  (Φ : V ⥤ W) [Φ.Additive]

/-- The cochain of the native functor-mapped homotopy is the mapped original cochain. -/
@[simp]
theorem ofHomotopy_mapHomotopy (h : Homotopy f g) :
    ofHomotopy (Φ.mapHomotopy h) = (ofHomotopy h).map Φ := by
  apply Cochain.ext
  intro p q hpq
  rfl

/-- The native homotopy preimage retains the original target cochain after mapping. -/
@[simp]
theorem ofHomotopy_preimageHomotopy_map [Φ.Full] [Φ.Faithful]
    (h : Homotopy ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    (ofHomotopy (Φ.preimageHomotopy h)).map Φ = ofHomotopy h := by
  rw [← ofHomotopy_mapHomotopy, Φ.mapHomotopy_preimageHomotopy]

/-- The actual degree-minus-one differential commutes with native homotopy preimages. -/
theorem δ_ofHomotopy_preimageHomotopy_map [Φ.Full] [Φ.Faithful]
    (h : Homotopy ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    (HomComplex.δ (-1) 0 (ofHomotopy (Φ.preimageHomotopy h))).map Φ =
      HomComplex.δ (-1) 0 (ofHomotopy h) := by
  rw [← HomComplex.δ_map, ofHomotopy_preimageHomotopy_map]

end CochainComplex.HomComplex.Cochain

namespace CochainComplex

variable (R : Type w) [Ring R]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]
  {W : Type u'} [Category.{v} W] [Preadditive W] [Linear R W]
  {C A : CochainComplex V ℤ} {f g : C ⟶ A}
  (Φ : V ⥤ W) [Φ.Additive] [Φ.Linear R] [Φ.Full] [Φ.Faithful]

/-- The actual native Hom-complex map carries the original homotopy cochain. -/
theorem linearHomComplexMapFunctor_ofHomotopy (h : Homotopy f g) :
    (linearHomComplexMapFunctor R Φ).f (-1) (HomComplex.Cochain.ofHomotopy h) =
      HomComplex.Cochain.ofHomotopy (Φ.mapHomotopy h) := by
  rw [linearHomComplexMapFunctor_f_apply, HomComplex.Cochain.ofHomotopy_mapHomotopy]

/-- The inverse Hom-complex component is the actual native homotopy preimage cochain. -/
theorem linearHomComplexFunctorIso_inv_ofHomotopy
    (h : Homotopy ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    (linearHomComplexFunctorIso R Φ (C := C) (A := A)).inv.f (-1)
        (HomComplex.Cochain.ofHomotopy h) =
      HomComplex.Cochain.ofHomotopy (Φ.preimageHomotopy h) := by
  apply HomComplex.Cochain.mapFunctor_injective Φ
  let e := linearHomComplexFunctorIso R Φ (C := C) (A := A)
  let L := linearHomComplex R
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
  have hcomp := congrArg (fun k : L ⟶ L =>
    k.f (-1) (HomComplex.Cochain.ofHomotopy h)) e.inv_hom_id
  have hinv :
      ((linearHomComplexFunctorIso R Φ (C := C) (A := A)).inv.f (-1)
        (HomComplex.Cochain.ofHomotopy h)).map Φ = HomComplex.Cochain.ofHomotopy h := by
    simpa only [L, e, HomologicalComplex.comp_f, HomologicalComplex.id_f,
      ModuleCat.comp_apply, ModuleCat.id_apply, linearHomComplexFunctorIso_hom,
      linearHomComplexMapFunctor_f_apply] using hcomp
  rw [HomComplex.Cochain.ofHomotopy_preimageHomotopy_map]
  exact hinv

/-- The inverse component has the original endpoint difference as its native differential. -/
theorem linearHomComplexFunctorIso_inv_ofHomotopy_δ
    (h : Homotopy ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :
    HomComplex.δ (-1) 0
        ((linearHomComplexFunctorIso R Φ (C := C) (A := A)).inv.f (-1)
          (HomComplex.Cochain.ofHomotopy h)) =
      HomComplex.Cochain.ofHom f - HomComplex.Cochain.ofHom g := by
  rw [linearHomComplexFunctorIso_inv_ofHomotopy, HomComplex.δ_ofHomotopy]

end CochainComplex
