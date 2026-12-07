/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimDerivedMilnor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnectingCoefficients
public import MathlibExt.Algebra.Homology.ExactSequenceCoefficients

/-!
# Exact coefficient comparison of native holim Milnor rows

Exact coefficients give a map of the actual native derived-limit Milnor rows.
The left endpoint uses the constructed R¹lim coefficient comparison and the
native homology coefficient tower isomorphism. The middle uses the actual
native holim coefficient chain map and native homology comparison. The right
uses the native limit comparison and the same homology tower isomorphism.

Both squares are earned from the original quotient and stage projections,
native triangle connecting naturality, and exact-product homology coordinates.
No coefficient product-preservation premise is used to construct the map.
Preservation of the indicated actual products and limit earns its isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialHolimMilnorCoefficients

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)] [HasCountableProducts (CochainComplex C ℤ)]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)] [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev mapped (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :=
  K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)

abbrev homologyTowerIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :=
  SequentialHolimHomologySequence.homologyCoefficientTowerIso F K i

def productComparison (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    F.obj ((sequentialProduct K).homology i) ⟶ (sequentialProduct (mapped F K)).homology i :=
  (NativeCoefficientHomology.iso F (sequentialProduct K) i).hom ≫
    homologyMap (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (fun n : ℕ => K.obj (op n))) i

/-- Exact-product homology coordinates identify the actual complex product
coefficient map with the original homology product coefficient map. -/
@[reassoc]
theorem productComparison_coordinates (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    productComparison F K i ≫ (sequentialProductHomologyIso (mapped F K) i).hom =
      F.map (sequentialProductHomologyIso K i).hom ≫
        piComparison F (fun n : ℕ => (K.obj (op n)).homology i) ≫
        sequentialProductMap (homologyTowerIso F K i).hom := by
  apply Pi.hom_ext
  intro n
  calc
    _ = (NativeCoefficientHomology.iso F (sequentialProduct K) i).hom ≫
        homologyMap (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun n : ℕ => K.obj (op n)) ≫
            Pi.π (fun n : ℕ => (mapped F K).obj (op n)) n) i := by
      rw [productComparison, Category.assoc, sequentialProductHomologyIso_hom_π,
        Category.assoc, ← homologyMap_comp]
    _ = F.map (homologyMap (Pi.π (fun n : ℕ => K.obj (op n)) n) i) ≫
        (NativeCoefficientHomology.iso F (K.obj (op n)) i).hom := by
      rw [piComparison_comp_π, NativeCoefficientHomology.iso_hom_naturality]
    _ = F.map (sequentialProductHomologyIso K i).hom ≫
        F.map (Pi.π (fun n : ℕ => (K.obj (op n)).homology i) n) ≫
        (NativeCoefficientHomology.iso F (K.obj (op n)) i).hom := by
      rw [← sequentialProductHomologyIso_hom_π, F.map_comp, Category.assoc]
    _ = _ := by
      simp only [Category.assoc, sequentialProductMap_π_assoc,
        piComparison_comp_π_assoc]; rfl

@[reassoc]
theorem inverse_product_coordinates (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    piComparison F (fun n : ℕ => (K.obj (op n)).homology i) ≫
        sequentialProductMap (homologyTowerIso F K i).hom ≫
        (sequentialProductHomologyIso (mapped F K) i).inv =
      F.map (sequentialProductHomologyIso K i).inv ≫ productComparison F K i := by
  apply (cancel_mono (sequentialProductHomologyIso (mapped F K) i).hom).1
  have hi : F.map (sequentialProductHomologyIso K i).inv ≫
      F.map (sequentialProductHomologyIso K i).hom = 𝟙 _ :=
    (F.mapIso (sequentialProductHomologyIso K i)).inv_hom_id
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    productComparison_coordinates, ← Category.assoc, hi, Category.id_comp]

/-- The actual coefficient map at the first-derived endpoint. -/
def left (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    F.obj (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i)) ⟶
      SequentialCoefficient.derivedOne.obj (sequentialHomologyTower (mapped F K) i) :=
  SequentialCoefficient.comparison F (sequentialHomologyTower K i) ≫
    SequentialCoefficient.derivedOne.map (homologyTowerIso F K i).hom

/-- The actual coefficient map at the native holim cohomology endpoint. -/
def middle (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    F.obj ((sequentialHomotopyLimit K).homology j) ⟶
      (sequentialHomotopyLimit (mapped F K)).homology j :=
  (NativeCoefficientHomology.iso F (sequentialHomotopyLimit K) j).hom ≫
    homologyMap (sequentialHomotopyLimitCoefficientMap F K) j

/-- The actual coefficient map at the ordinary homology-tower limit endpoint. -/
def right (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    F.obj (limit (sequentialHomologyTower K j)) ⟶ limit (sequentialHomologyTower (mapped F K) j) :=
  SequentialConnectingCoefficients.limitMap F (sequentialHomologyTower K j) ≫
    limMap (homologyTowerIso F K j).hom

@[reassoc]
theorem left_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    F.map (sequentialRightDerivedOneπ (sequentialHomologyTower K i)) ≫ left F K i =
      piComparison F (fun n : ℕ => (K.obj (op n)).homology i) ≫
        sequentialProductMap (homologyTowerIso F K i).hom ≫
        sequentialRightDerivedOneπ (sequentialHomologyTower (mapped F K) i) := by
  rw [left, ← Category.assoc, SequentialCoefficient.comparison_projection,
    Category.assoc, ← sequentialRightDerivedOneπ_naturality]

@[reassoc]
theorem product_boundary (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    productComparison F K i ≫ SequentialHolimHomologySequence.boundary (mapped F K) i j h =
      F.map (SequentialHolimHomologySequence.boundary K i j h) ≫ middle F K j := by
  simpa only [productComparison, middle, Category.assoc] using
    (SequentialHolimHomologySequence.boundary_coefficient_naturality F K i j h).symm

/-- The actual coefficient map commutes with the actual holim Milnor injection. -/
@[reassoc]
theorem injection_naturality (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    left F K i ≫ SequentialHolimDerivedMilnor.injection (mapped F K) i j h =
      F.map (SequentialHolimDerivedMilnor.injection K i j h) ≫ middle F K j := by
  apply (cancel_epi (F.map (sequentialRightDerivedOneπ (sequentialHomologyTower K i)))).1
  calc
    _ = piComparison F (fun n : ℕ => (K.obj (op n)).homology i) ≫
        sequentialProductMap (homologyTowerIso F K i).hom ≫
        (sequentialProductHomologyIso (mapped F K) i).inv ≫
          SequentialHolimHomologySequence.boundary (mapped F K) i j h := by
      rw [left_projection_assoc, SequentialHolimDerivedMilnor.injection_projection]
    _ = F.map (sequentialProductHomologyIso K i).inv ≫
        F.map (SequentialHolimHomologySequence.boundary K i j h) ≫ middle F K j := by
      rw [inverse_product_coordinates_assoc, product_boundary]
    _ = F.map (sequentialRightDerivedOneπ (sequentialHomologyTower K i) ≫
        SequentialHolimDerivedMilnor.injection K i j h) ≫ middle F K j := by
      rw [SequentialHolimDerivedMilnor.injection_projection, F.map_comp]
    _ = _ := by rw [F.map_comp, Category.assoc]

/-- The actual native coefficient chain map preserves every actual native stage map. -/
@[reassoc]
theorem stage_naturality (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    sequentialHomotopyLimitCoefficientMap F K ≫ SequentialHolimTriangles.stage (mapped F K) n =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialHolimTriangles.stage K n) := by
  have hp : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialHolimTriangles.projection K) ≫
      piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)) =
    sequentialHomotopyLimitCoefficientMap F K ≫ SequentialHolimTriangles.projection (mapped F K) := by
    simpa only [SequentialHolimTriangles.coefficientMap_hom₁,
      SequentialHolimTriangles.coefficientMap_hom₂] using
      (SequentialHolimTriangles.coefficientMap F K).comm₁
  rw [SequentialHolimTriangles.stage, SequentialHolimTriangles.stage,
    ← Category.assoc, ← hp, Category.assoc, piComparison_comp_π, ← Functor.map_comp]

@[reassoc]
theorem right_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) (n : ℕ) :
    right F K j ≫ limit.π (sequentialHomologyTower (mapped F K) j) (op n) =
      F.map (limit.π (sequentialHomologyTower K j) (op n)) ≫
        (NativeCoefficientHomology.iso F (K.obj (op n)) j).hom := by
  rw [right, Category.assoc, limMap_π, ← Category.assoc,
    SequentialConnectingCoefficients.limitMap_projection]
  rfl

/-- The actual coefficient map commutes with the native holim Milnor edge,
as checked through all its original native stage maps. -/
@[reassoc]
theorem edge_naturality (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    middle F K j ≫ SequentialHolimDerivedMilnor.edge (mapped F K) i j h =
      F.map (SequentialHolimDerivedMilnor.edge K i j h) ≫ right F K j := by
  apply limit.hom_ext
  intro n
  calc
    _ = (NativeCoefficientHomology.iso F (sequentialHomotopyLimit K) j).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (SequentialHolimTriangles.stage K n.unop)) j := by
      rw [middle, Category.assoc, SequentialHolimDerivedMilnor.edge_projection,
        Category.assoc, ← homologyMap_comp, stage_naturality]
    _ = F.map (homologyMap (SequentialHolimTriangles.stage K n.unop) j) ≫
        (NativeCoefficientHomology.iso F (K.obj n) j).hom :=
      (NativeCoefficientHomology.iso_hom_naturality F (SequentialHolimTriangles.stage K n.unop) j).symm
    _ = _ := by
      rw [Category.assoc, right_projection, ← F.map_comp,
        SequentialHolimDerivedMilnor.edge_projection]

/-- The actual coefficient product map commutes with the original complex
homology difference at every degree. -/
@[reassoc]
theorem product_difference (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    F.map (homologyMap (sequentialDifference K) i) ≫ productComparison F K i =
      productComparison F K i ≫ homologyMap (sequentialDifference (mapped F K)) i := by
  rw [productComparison, productComparison, ← Category.assoc,
    NativeCoefficientHomology.iso_hom_naturality, Category.assoc,
    ← homologyMap_comp, sequentialDifference_piComparison,
    homologyMap_comp, ← Category.assoc]

/-- The actual coefficient projection map commutes with the original native
holim projection on cohomology. -/
@[reassoc]
theorem product_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ) :
    F.map (homologyMap (SequentialHolimTriangles.projection K) j) ≫ productComparison F K j =
      middle F K j ≫ homologyMap (SequentialHolimTriangles.projection (mapped F K)) j := by
  have hp : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialHolimTriangles.projection K) ≫
      piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)) =
    sequentialHomotopyLimitCoefficientMap F K ≫ SequentialHolimTriangles.projection (mapped F K) := by
    simpa only [SequentialHolimTriangles.coefficientMap_hom₁,
      SequentialHolimTriangles.coefficientMap_hom₂] using
      (SequentialHolimTriangles.coefficientMap F K).comm₁
  rw [productComparison, middle, ← Category.assoc,
    NativeCoefficientHomology.iso_hom_naturality, Category.assoc,
    ← homologyMap_comp, hp, homologyMap_comp, ← Category.assoc]

/-- Exact coefficients give a map of the full actual native five-object LES,
with the actual coefficient product and holim maps at all five objects. -/
def sequenceMap (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    SequentialHolimHomologySequence.nativeSequence K i j h ⋙ F ⟶
      SequentialHolimHomologySequence.nativeSequence (mapped F K) i j h :=
  ComposableArrows.homMk₄ (productComparison F K i) (productComparison F K i)
    (middle F K j) (productComparison F K j) (productComparison F K j)
    (product_difference F K i) (product_boundary F K i j h).symm
    (product_projection F K j) (product_difference F K j)

/-- The source of the actual coefficient LES map is itself the genuine exact
coefficient image of the original native sequence. -/
theorem coefficientSequence_exact (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    (SequentialHolimHomologySequence.nativeSequence K i j h ⋙ F).Exact :=
  ComposableArrows.Exact.mapCoefficients F
    (SequentialHolimHomologySequence.nativeSequence_exact K i j h)

/-- The resulting actual map of native derived-limit Milnor rows. -/
def map (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) :
    (SequentialHolimDerivedMilnor.shortComplex K i j h).map F ⟶
      SequentialHolimDerivedMilnor.shortComplex (mapped F K) i j h where
  τ₁ := left F K i
  τ₂ := middle F K j
  τ₃ := right F K j
  comm₁₂ := injection_naturality F K i j h
  comm₂₃ := edge_naturality F K i j h

/-- The actual coefficient map of phantom objects is the native kernel lift
of the mapped original inclusion followed by the native holim cohomology map. -/
def phantomComparison (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    F.obj (kernel (SequentialHolimDerivedMilnor.edge K i j h)) ⟶
      kernel (SequentialHolimDerivedMilnor.edge (mapped F K) i j h) :=
  kernel.lift (SequentialHolimDerivedMilnor.edge (mapped F K) i j h)
    (F.map (kernel.ι (SequentialHolimDerivedMilnor.edge K i j h)) ≫ middle F K j) (by
      rw [Category.assoc, edge_naturality, ← Category.assoc, ← F.map_comp,
        kernel.condition, F.map_zero, CategoryTheory.Limits.zero_comp])

/-- The actual R¹lim coefficient map and the actual native phantom kernel
map agree under the earned phantom-object identifications. -/
@[reassoc]
theorem phantomIso_naturality (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (i j : ℤ) (h : i + 1 = j) :
    left F K i ≫ (SequentialHolimDerivedMilnor.phantomIso (mapped F K) i j h).hom =
      F.map (SequentialHolimDerivedMilnor.phantomIso K i j h).hom ≫
        phantomComparison F K i j h := by
  apply (cancel_mono (kernel.ι (SequentialHolimDerivedMilnor.edge (mapped F K) i j h))).1
  rw [Category.assoc, SequentialHolimDerivedMilnor.phantomIso_hom_ι,
    phantomComparison, Category.assoc, kernel.lift_ι, ← Category.assoc, ← F.map_comp,
    SequentialHolimDerivedMilnor.phantomIso_hom_ι, injection_naturality]

/-- Preservation of the actual preceding homology product earns the left
first-derived coefficient isomorphism. -/
instance left_isIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ)
    [PreservesLimit (Discrete.functor (fun n : ℕ => (K.obj (op n)).homology i)) F] :
    IsIso (left F K i) := by
  dsimp only [left]
  infer_instance

/-- Preservation of the actual complex product earns the middle native holim
coefficient isomorphism. -/
instance middle_isIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ)
    [PreservesLimit (Discrete.functor (fun n : ℕ => K.obj (op n)))
      (F.mapHomologicalComplex (ComplexShape.up ℤ))] : IsIso (middle F K j) := by
  dsimp only [middle]
  infer_instance

/-- Preservation of the actual current homology-tower limit earns the right
coefficient isomorphism. -/
instance right_isIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (j : ℤ)
    [PreservesLimit (sequentialHomologyTower K j) F] : IsIso (right F K j) := by
  dsimp only [right, SequentialConnectingCoefficients.limitMap]
  infer_instance

/-- The three genuine limit-preservation conditions earn invertibility of the
actual coefficient Milnor row map; no output-row isomorphism is an input. -/
instance map_isIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j)
    [PreservesLimit (Discrete.functor (fun n : ℕ => (K.obj (op n)).homology i)) F]
    [PreservesLimit (Discrete.functor (fun n : ℕ => K.obj (op n)))
      (F.mapHomologicalComplex (ComplexShape.up ℤ))]
    [PreservesLimit (sequentialHomologyTower K j) F] : IsIso (map F K i j h) :=
  ShortComplex.isIso_of_isIso _

end CochainComplex.SequentialHolimMilnorCoefficients
