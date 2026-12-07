/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimTriangles
public import MathlibExt.Algebra.Homology.CochainTriangleCoefficients
public import MathlibExt.Algebra.Homology.SequentialMilnor
public import MathlibExt.Algebra.Homology.ExactSequenceFour

/-!
# The exact native product-difference holim homology sequence

The native inverse-rotated cone triangle gives an exact sequence
Hⁱ(P K) → Hⁱ(P K) → Hʲ(holim K) → Hʲ(P K) → Hʲ(P K), where j=i+1.
The native homotopy-category homology objects are retained with their canonical
identifications to actual complex homology. Exact countable products identify
the outer maps with the original differences on the homology towers.

Neither transition epimorphy nor epimorphy of the complex product difference
is required. Strict tower maps and exact coefficient functors commute with the
actual native connecting and product-projection maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated HomologicalComplex Opposite

namespace CochainComplex.SequentialHolimHomologySequence

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts (CochainComplex C ℤ)]

abbrev homology (i : ℤ) : HomotopyCategory C (ComplexShape.up ℤ) ⥤ C :=
  (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift i

abbrev productObject (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :=
  (homology (C := C) i).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
    (sequentialProduct K))

abbrev holimObject (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :=
  (homology (C := C) i).obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
    (sequentialHomotopyLimit K))

def difference (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) : productObject K i ⟶ productObject K i :=
  (homology (C := C) i).map (SequentialHolimTriangles.triangleh K).mor₂

def connecting (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    productObject K i ⟶ holimObject K j :=
  (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
    (SequentialHolimTriangles.triangleh K) i j h

def projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) : holimObject K j ⟶ productObject K j :=
  (homology (C := C) j).map (SequentialHolimTriangles.triangleh K).mor₁

/-- The five-object native sequence around one holim homology object. -/
def sequence (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    ComposableArrows C 4 :=
  mk₄ (difference K i) (connecting K i j h) (projection K j) (difference K j)

/-- Distinguished-triangle exactness earns the complete five-object sequence. -/
theorem sequence_exact (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (sequence K i j h).Exact :=
  exact_of_δ₀
    (((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₃
      (SequentialHolimTriangles.triangleh K) (SequentialHolimTriangles.distinguished K) i j h)
      .exact_toComposableArrows)
    (exact_of_δ₀
      (((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₁
        (SequentialHolimTriangles.triangleh K) (SequentialHolimTriangles.distinguished K) i j h)
        .exact_toComposableArrows)
      (((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₂
        (SequentialHolimTriangles.triangleh K) (SequentialHolimTriangles.distinguished K) j)
        .exact_toComposableArrows))

/-- Canonical exact-product coordinates on the native product homology object. -/
def productIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    productObject K i ≅ sequentialProduct (sequentialHomologyTower K i) :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).app (sequentialProduct K) ≪≫
    sequentialProductHomologyIso K i

/-- The native homotopy homology factor is the actual holim complex homology. -/
def holimIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    holimObject K j ≅ (sequentialHomotopyLimit K).homology j :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).app
    (sequentialHomotopyLimit K)

/-- Under the canonical product coordinates, the actual outer arrow is the
original difference of the homology tower. -/
@[reassoc]
theorem difference_productIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    difference K i ≫ (productIso K i).hom =
      (productIso K i).hom ≫ sequentialDifference (sequentialHomologyTower K i) := by
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ homology (C := C) i).map
      (sequentialDifference K) ≫
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).hom.app (sequentialProduct K) ≫
      (sequentialProductHomologyIso K i).hom = _
  rw [← Category.assoc,
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).hom.naturality,
    Category.assoc, homologyMap_sequentialDifference_comp_productHomologyIso]
  simp only [productIso, Iso.trans_hom, Category.assoc]

/-- The connecting arrow read on actual cohomology is the native third-arrow
shifted homology map of the original inverse-rotated cone triangle. -/
def boundary (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (sequentialProduct K).homology i ⟶ (sequentialHomotopyLimit K).homology j :=
  CochainTriangleHomology.boundary (SequentialHolimTriangles.triangle K) i j h

@[reassoc]
theorem connecting_holimIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    connecting K i j h ≫ (holimIso K j).hom =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).hom.app
        (sequentialProduct K) ≫ boundary K i j h := by
  rw [connecting, holimIso, SequentialHolimTriangles.triangleh,
    CochainTriangleHomology.homotopy_boundary]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

@[reassoc]
theorem projection_productIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    projection K j ≫ (productIso K j).hom =
      (holimIso K j).hom ≫ homologyMap (SequentialHolimTriangles.projection K) j ≫
        (sequentialProductHomologyIso K j).hom := by
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ homology (C := C) j).map
      (SequentialHolimTriangles.projection K) ≫
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).hom.app (sequentialProduct K) ≫
      (sequentialProductHomologyIso K j).hom = _
  rw [← Category.assoc,
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).hom.naturality,
    Category.assoc]
  rfl

/-- Product homology coordinates are natural for the actual strict tower map. -/
@[reassoc]
theorem productHomologyIso_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) (i : ℤ) :
    homologyMap (sequentialProductMap a) i ≫ (sequentialProductHomologyIso L i).hom =
      (sequentialProductHomologyIso K i).hom ≫
        sequentialProductMap (sequentialHomologyTowerMap a i) := by
  change (homologyFunctor C (ComplexShape.up ℤ) i).map (sequentialProductMap a) ≫
      (PreservesProduct.iso (homologyFunctor C (ComplexShape.up ℤ) i)
        (fun n : ℕ => L.obj (op n))).hom = _
  simp only [PreservesProduct.iso_hom, sequentialProductHomologyIso]
  exact sequentialProductMap_piComparison (homologyFunctor C (ComplexShape.up ℤ) i) a

/-- The actual connecting boundary is natural under the actual native holim
map and original product map. -/
@[reassoc]
theorem boundary_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) :
    homologyMap (sequentialProductMap a) i ≫ boundary L i j h =
      boundary K i j h ≫ homologyMap (sequentialHomotopyLimitMap a) j := by
  simpa only [boundary, SequentialHolimTriangles.map_hom₁, SequentialHolimTriangles.map_hom₃] using
    CochainTriangleHomology.boundary_naturality (SequentialHolimTriangles.map a) i j h

/-- The same exact five-object sequence is presented in actual complex
homology, with the actual native boundary and projection maps. -/
def nativeSequence (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    ComposableArrows C 4 :=
  mk₄ (homologyMap (sequentialDifference K) i) (boundary K i j h)
    (homologyMap (SequentialHolimTriangles.projection K) j)
    (homologyMap (sequentialDifference K) j)

/-- The original homotopy-to-complex factors identify all five actual objects
and maps, including the literal native connecting map. -/
def nativeSequenceIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    sequence K i j h ≅ nativeSequence K i j h :=
  ComposableArrows.isoMk₄
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).app (sequentialProduct K))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).app (sequentialProduct K))
    (holimIso K j)
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).app (sequentialProduct K))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).app (sequentialProduct K))
    (by
      exact (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).hom.naturality
        (sequentialDifference K))
    (connecting_holimIso K i j h)
    (by
      exact (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).hom.naturality
        (SequentialHolimTriangles.projection K))
    (by
      exact (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).hom.naturality
        (sequentialDifference K))

theorem nativeSequence_exact (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (nativeSequence K i j h).Exact :=
  ComposableArrows.exact_of_iso (nativeSequenceIso K i j h) (sequence_exact K i j h)

/-- Strict tower maps act on the full actual native five-object sequence. -/
def nativeSequenceMap {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (i j : ℤ) (h : i + 1 = j) : nativeSequence K i j h ⟶ nativeSequence L i j h :=
  homMk₄ (homologyMap (sequentialProductMap a) i) (homologyMap (sequentialProductMap a) i)
    (homologyMap (sequentialHomotopyLimitMap a) j)
    (homologyMap (sequentialProductMap a) j) (homologyMap (sequentialProductMap a) j)
    (by
      rw [← homologyMap_comp, ← homologyMap_comp, ← sequentialDifference_naturality])
    (boundary_naturality a i j h).symm
    (by
      rw [← homologyMap_comp, ← homologyMap_comp, SequentialHolimTriangles.projection_naturality])
    (by
      rw [← homologyMap_comp, ← homologyMap_comp, ← sequentialDifference_naturality])

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The actual homology tower coefficient isomorphism, constructed from native
exact coefficient homology at every stage. -/
def homologyCoefficientTowerIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    sequentialHomologyTower K i ⋙ F ≅
      sequentialHomologyTower (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) i :=
  NatIso.ofComponents (fun n => NativeCoefficientHomology.iso F (K.obj n) i)
    (fun a => NativeCoefficientHomology.iso_hom_naturality F (K.map a) i)

/-- Exact coefficients commute with the actual native connecting boundary.
The source and target are the actual coefficient product and holim maps. -/
@[reassoc]
theorem boundary_coefficient_naturality (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    F.map (boundary K i j h) ≫ (NativeCoefficientHomology.iso F (sequentialHomotopyLimit K) j).hom ≫
        homologyMap (sequentialHomotopyLimitCoefficientMap F K) j =
      (NativeCoefficientHomology.iso F (sequentialProduct K) i).hom ≫
        homologyMap (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n : ℕ => K.obj (op n))) i ≫
        boundary (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) i j h := by
  simpa only [boundary, SequentialHolimTriangles.coefficientMap_hom₁,
    SequentialHolimTriangles.coefficientMap_hom₃] using
    CochainTriangleHomology.boundary_coefficient_triangle_map F
      (SequentialHolimTriangles.triangle K)
      (SequentialHolimTriangles.triangle (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)))
      (SequentialHolimTriangles.coefficientMap F K) i j h

end Coefficients

end CochainComplex.SequentialHolimHomologySequence
