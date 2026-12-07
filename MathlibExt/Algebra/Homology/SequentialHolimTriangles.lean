/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitAdditive
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.Functor
public meta import Lean.Elab.Tactic.Omega

/-!
# The actual product-difference connecting triangle of a sequential holim

Inverse rotation of the original native cone triangle gives the triangle with
objects holim K, P K and P K. Its middle map is the original product difference.
The first map retains the native inverse-rotation sign and shift cancellation,
and the last map is the original native cone inclusion with shift cancellation.

Strict tower maps and additive coefficient maps act on this same triangle.
Their holim components are exactly the existing native cone/product maps. The
triangle becomes distinguished in the native homotopy category without any
epimorphism hypothesis on the product difference.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CategoryTheory.Pretriangulated

namespace CochainComplex.SequentialHolimTriangles

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]

private theorem predecessor : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

/-- The two existing native strict cone-map constructions agree on their
actual cone projections. -/
theorem mapArrowHom_eq_map {K L K' L' : CochainComplex C ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : Arrow.mk f ⟶ Arrow.mk g) :
    homotopyCofiber.mapArrowHom f g predecessor a =
      mappingCone.map f g a.left a.right a.w.symm := by
  apply HomologicalComplex.hom_ext
  intro i
  apply (mappingCone.ext_to_iff g i (i + 1) rfl _ _).2
  constructor
  · rw [mappingCone.mapArrowHom_first]
    symm
    apply (mappingCone.ext_from_iff f (i + 1) i rfl _ _).2
    constructor <;> simp [mappingCone.map, CochainComplex.HomComplex.Cochain.comp_v,
      Category.assoc]
  · rw [mappingCone.mapArrowHom_second]
    symm
    apply (mappingCone.ext_from_iff f (i + 1) i rfl _ _).2
    constructor <;> simp [mappingCone.map, CochainComplex.HomComplex.Cochain.comp_v,
      Category.assoc]

variable [HasCountableProducts (CochainComplex C ℤ)]

/-- The original native cone triangle, before inverse rotation. -/
abbrev coneTriangle (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) : Triangle (CochainComplex C ℤ) :=
  mappingCone.triangle (sequentialDifference K)

/-- The actual connecting triangle is the native inverse rotation. -/
def triangle (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) : Triangle (CochainComplex C ℤ) :=
  (coneTriangle K).invRotate

@[simp]
theorem triangle_obj₁ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (triangle K).obj₁ = sequentialHomotopyLimit K := rfl

@[simp]
theorem triangle_obj₂ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (triangle K).obj₂ = sequentialProduct K := rfl

@[simp]
theorem triangle_obj₃ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (triangle K).obj₃ = sequentialProduct K := rfl

/-- The middle arrow is literally the existing identity-minus-transition difference. -/
@[simp]
theorem triangle_mor₂ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (triangle K).mor₂ = sequentialDifference K := rfl

/-- The first native triangle arrow is an actual cochain map to the original product. -/
abbrev projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialHomotopyLimit K ⟶ sequentialProduct K := (triangle K).mor₁

/-- Every native stage map uses this actual product projection and the original
product coordinate. The corresponding cohomology maps will be compatible. -/
def stage (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    sequentialHomotopyLimit K ⟶ K.obj (op n) :=
  projection K ≫ Pi.π (fun n : ℕ => K.obj (op n)) n

/-- The actual native morphism of product-difference connecting triangles. -/
def map {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) : triangle K ⟶ triangle L :=
  (Pretriangulated.invRotate (CochainComplex C ℤ)).map
    (mappingCone.triangleMap (sequentialDifference K) (sequentialDifference L)
      (sequentialProductMap a) (sequentialProductMap a) (sequentialDifference_naturality a).symm)

/-- Its holim component is the actual already constructed shifted-cone map. -/
@[simp]
theorem map_hom₁ {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) :
    (map a).hom₁ = sequentialHomotopyLimitMap a := by
  change (CochainComplex.shiftFunctor C (-1)).map
    (mappingCone.map (sequentialDifference K) (sequentialDifference L)
      (sequentialProductMap a) (sequentialProductMap a) (sequentialDifference_naturality a).symm) = _
  rw [← mapArrowHom_eq_map _ _ (sequentialDifferenceArrowMap a)]; rfl

@[simp]
theorem map_hom₂ {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) :
    (map a).hom₂ = sequentialProductMap a := rfl

@[simp]
theorem map_hom₃ {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) :
    (map a).hom₃ = sequentialProductMap a := rfl

/-- The actual native triangle projection is natural for the actual native
holim and product maps. -/
@[reassoc]
theorem projection_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) :
    projection K ≫ sequentialProductMap a = sequentialHomotopyLimitMap a ≫ projection L := by
  simpa only [map_hom₁, map_hom₂] using (map a).comm₁

/-- The native stage maps are natural under strict original tower maps. -/
@[reassoc]
theorem stage_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) (n : ℕ) :
    sequentialHomotopyLimitMap a ≫ stage L n = stage K n ≫ a.app (op n) := by
  have hp := projection_naturality a
  rw [stage, stage, ← Category.assoc, ← hp, Category.assoc,
    sequentialProductMap_π, ← Category.assoc]

/-- The triangle in the native homotopy category. -/
def triangleh (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    Triangle (HomotopyCategory C (ComplexShape.up ℤ)) :=
  (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj (triangle K)

/-- Native inverse rotation earns the distinguished-triangle property. -/
theorem distinguished (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    triangleh K ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ)) := by
  let e := ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangleInvRotateIso).symm.app
    (coneTriangle K)
  have hd := inv_rot_of_distTriang _
    (HomotopyCategory.mappingCone_triangleh_distinguished (sequentialDifference K))
  exact isomorphic_distinguished _ hd _ e.symm

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts (CochainComplex D ℤ)] (F : C ⥤ D) [F.Additive]

/-- Additive coefficients and the original actual product square give a map
of the original unrotated native cone triangles. -/
def coefficientConeMap (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.obj (coneTriangle K) ⟶
      coneTriangle (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  (mappingCone.mapTriangleIso (sequentialDifference K) F).hom ≫
    mappingCone.triangleMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference K))
      (sequentialDifference (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)))
      (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)))
      (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)))
      (sequentialDifference_piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) K)

@[simp]
theorem coefficientConeMap_hom₃ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (coefficientConeMap F K).hom₃ = sequentialHomotopyLimitConeCoefficientMap F K := by
  change (mappingCone.mapHomologicalComplexIso (sequentialDifference K) F).hom ≫
      mappingCone.map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference K))
        (sequentialDifference (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)))
        (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)))
        (piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)))
        (sequentialDifference_piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) K) = _
  rw [sequentialHomotopyLimitConeCoefficientMap, mapArrowHom_eq_map]; rfl

/-- Native inverse rotation and shift comparison give the actual coefficient
map of connecting triangles, without a product-preservation premise. -/
def coefficientMap (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.obj (triangle K) ⟶
      triangle (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangleInvRotateIso).inv.app (coneTriangle K) ≫
    (Pretriangulated.invRotate (CochainComplex D ℤ)).map (coefficientConeMap F K)

/-- Its holim component is the actual existing native holim coefficient map. -/
@[simp]
theorem coefficientMap_hom₁ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (coefficientMap F K).hom₁ = sequentialHomotopyLimitCoefficientMap F K := by
  change ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).hom.app
      (sequentialHomotopyLimitCone K) ≫
    (CochainComplex.shiftFunctor D (-1)).map (coefficientConeMap F K).hom₃ = _
  rw [coefficientConeMap_hom₃]; rfl

@[simp]
theorem coefficientMap_hom₂ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (coefficientMap F K).hom₂ =
      piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)) := by
  change 𝟙 _ ≫ (𝟙 _ ≫ _) = _
  simp only [Category.id_comp]

@[simp]
theorem coefficientMap_hom₃ (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    (coefficientMap F K).hom₃ =
      piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)) := by
  change 𝟙 _ ≫ (𝟙 _ ≫ _) = _
  simp only [Category.id_comp]

end Coefficients

end CochainComplex.SequentialHolimTriangles
