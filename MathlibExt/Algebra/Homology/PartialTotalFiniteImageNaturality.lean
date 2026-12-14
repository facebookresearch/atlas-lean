/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalBicomplexFunctors

/-!
# Bicomplex naturality of finite partial-total image coordinates

The original finite-stage image coordinate of the homology filtration is
natural in a bicomplex morphism. Its other map is the native image map of
the actual partial-total homology square. This supplies finite-coordinate
transport for classes before their cokernel graded projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Homology preserves the original partial-total augmentation square. -/
@[reassoc]
theorem partialTotalHomologyMap_toTotal (φ : K ⟶ L) (n p : ℕ) :
    HomologicalComplex.homologyMap (K.partialTotalHom φ p) n ≫
        HomologicalComplex.homologyMap (L.partialTotalι p) n =
      HomologicalComplex.homologyMap (K.partialTotalι p) n ≫
        HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
    (K.partialTotalHom_ι_naturality φ p)

/-- The native image map in the actual finite partial-total coordinates. -/
def partialTotalFiniteHomologyImageMap (φ : K ⟶ L) (n p : ℕ) :
    image (HomologicalComplex.homologyMap (K.partialTotalι p) n) ⟶
      image (HomologicalComplex.homologyMap (L.partialTotalι p) n) :=
  image.map (Arrow.homMk' (HomologicalComplex.homologyMap (K.partialTotalHom φ p) n)
    (HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n)
    (partialTotalHomologyMap_toTotal φ n p))

/-- The actual finite image map preserves the original image inclusion. -/
@[reassoc]
theorem partialTotalFiniteHomologyImageMap_ι (φ : K ⟶ L) (n p : ℕ) :
    partialTotalFiniteHomologyImageMap φ n p ≫
        image.ι (HomologicalComplex.homologyMap (L.partialTotalι p) n) =
      image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n) ≫
        HomologicalComplex.homologyMap (total.map φ (ComplexShape.down ℕ)) n :=
  image.map_ι _

/-- The actual finite image map preserves the original image epimorphism. -/
@[reassoc]
theorem partialTotalFiniteHomologyImageMap_factor (φ : K ⟶ L) (n p : ℕ) :
    factorThruImage (HomologicalComplex.homologyMap (K.partialTotalι p) n) ≫
        partialTotalFiniteHomologyImageMap φ n p =
      HomologicalComplex.homologyMap (K.partialTotalHom φ p) n ≫
        factorThruImage (HomologicalComplex.homologyMap (L.partialTotalι p) n) :=
  image.factor_map _

/-- The original finite-stage image coordinate is natural under a bicomplex
morphism and its actual homology-filtration map. -/
@[reassoc]
theorem partialTotalHomologyFiltrationObjIsoImage_hom_bicomplex_naturality
    (φ : K ⟶ L) (n p : ℕ) :
    partialTotalHomologyFiltrationMapComponent φ n ((p : ℤ) : EInt) ≫
        (L.partialTotalHomologyFiltrationObjIsoImage n p).hom =
      (K.partialTotalHomologyFiltrationObjIsoImage n p).hom ≫
        partialTotalFiniteHomologyImageMap φ n p := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap (L.partialTotalι p) n))).1
  simp only [Category.assoc,
    L.partialTotalHomologyFiltrationObjIsoImage_hom_comp_ι,
    partialTotalHomologyFiltrationMapComponent_ι,
    partialTotalFiniteHomologyImageMap_ι,
    K.partialTotalHomologyFiltrationObjIsoImage_hom_comp_ι_assoc]

/-- Inverse finite-coordinate naturality for the same original image maps. -/
@[reassoc]
theorem partialTotalHomologyFiltrationObjIsoImage_inv_bicomplex_naturality
    (φ : K ⟶ L) (n p : ℕ) :
    (K.partialTotalHomologyFiltrationObjIsoImage n p).inv ≫
        partialTotalHomologyFiltrationMapComponent φ n ((p : ℤ) : EInt) =
      partialTotalFiniteHomologyImageMap φ n p ≫
        (L.partialTotalHomologyFiltrationObjIsoImage n p).inv := by
  have h := ((K.partialTotalHomologyFiltrationObjIsoImage n p).inv ≫=
    partialTotalHomologyFiltrationObjIsoImage_hom_bicomplex_naturality φ n p) =≫
      (L.partialTotalHomologyFiltrationObjIsoImage n p).inv
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

/-- The original degree-zero graded image coordinate is natural under the
actual cokernel graded map and finite partial-total image map. -/
@[reassoc]
theorem partialTotalHomologyGradedPieceZeroIsoImage_hom_naturality
    (φ : K ⟶ L) (n : ℕ) :
    partialTotalHomologyGradedMap φ n 0 ≫
        (L.partialTotalHomologyGradedPieceZeroIsoImage n).hom =
      (K.partialTotalHomologyGradedPieceZeroIsoImage n).hom ≫
        partialTotalFiniteHomologyImageMap φ n 0 := by
  apply (cancel_epi (K.partialTotalHomologyGradedπ n 0)).1
  simp only [Category.assoc, partialTotalHomologyGradedπ_map_assoc,
    L.partialTotalHomologyGradedπ_zero_comp_zeroIsoImage_hom,
    K.partialTotalHomologyGradedπ_zero_comp_zeroIsoImage_hom_assoc,
    partialTotalHomologyFiltrationObjIsoImage_hom_bicomplex_naturality]

/-- Inverse naturality of the same original degree-zero image coordinate. -/
@[reassoc]
theorem partialTotalHomologyGradedPieceZeroIsoImage_inv_naturality
    (φ : K ⟶ L) (n : ℕ) :
    (K.partialTotalHomologyGradedPieceZeroIsoImage n).inv ≫
        partialTotalHomologyGradedMap φ n 0 =
      partialTotalFiniteHomologyImageMap φ n 0 ≫
        (L.partialTotalHomologyGradedPieceZeroIsoImage n).inv := by
  have h := ((K.partialTotalHomologyGradedPieceZeroIsoImage n).inv ≫=
    partialTotalHomologyGradedPieceZeroIsoImage_hom_naturality φ n) =≫
      (L.partialTotalHomologyGradedPieceZeroIsoImage n).inv
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

end HomologicalComplex₂
