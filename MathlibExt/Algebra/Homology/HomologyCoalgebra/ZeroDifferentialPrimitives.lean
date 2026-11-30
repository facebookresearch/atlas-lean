/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ZeroDifferential
public import MathlibExt.CategoryTheory.GradedObject.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Primitive kernels under zero-differential homology

In a preadditive monoidal category, a comonoid C and a chosen map η from the
tensor unit have primitive equation Δ_C minus the two unit-insertion terms.
An additive strong monoidal functor transports this equation through its inverse
tensor map. Native kernel comparison therefore gives a natural primitive map,
and kernel preservation makes that map an isomorphism.

Restricted homology on zero-differential complexes is both strong monoidal and an
equivalence. It supplies the primitive comparison isomorphism without flatness,
projectivity or a comparison-isomorphism premise. The chosen unit map need not
be a comonoid morphism to define the primitive equation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v w z

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The categorical primitive equation of a comonoid and a chosen unit map is
its coproduct minus the right and left unit-insertion maps. -/
def primitiveEquation (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) : X ⟶ X ⊗ X :=
  Δ[X] - ((ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) + (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X))

private theorem rightInsertion_naturality {X Y : C}
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (hη : η ≫ f = η') :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) ≫ (f ⊗ₘ f) =
      f ≫ (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η') := by
  rw [tensorHom_comp_tensorHom, Category.id_comp, hη, tensorHom_def,
    ← rightUnitor_inv_naturality_assoc, id_tensorHom]

private theorem leftInsertion_naturality {X Y : C}
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (hη : η ≫ f = η') :
    (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X) ≫ (f ⊗ₘ f) =
      f ≫ (λ_ Y).inv ≫ (η' ⊗ₘ 𝟙 Y) := by
  rw [tensorHom_comp_tensorHom, Category.id_comp, hη, tensorHom_def',
    ← leftUnitor_inv_naturality_assoc, tensorHom_id]

/-- Comonoid maps preserving two chosen unit maps intertwine the primitive equations. -/
@[reassoc]
theorem primitiveEquation_naturality {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    primitiveEquation X η ≫ (f ⊗ₘ f) = f ≫ primitiveEquation Y η' := by
  simp only [primitiveEquation, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_add, Category.assoc]
  rw [IsComonHom.hom_comul, rightInsertion_naturality η η' f hη,
    leftInsertion_naturality η η' f hη]

variable {D : Type w} [Category.{z} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

/--
The native image comonoid uses the actual inverse tensor comparison and inverse unit map of the
strong monoidal functor.
-/
local instance mappedComonoid (X : C) [ComonObj X] : ComonObj (F.obj X) :=
  Functor.obj.instComonObj X F

/-- The chosen unit map transported by a strong monoidal functor uses its actual
unit comparison followed by the image of that map. -/
def primitivePoint {X : C} (η : 𝟙_ C ⟶ X) : 𝟙_ D ⟶ F.obj X :=
  Functor.LaxMonoidal.ε F ≫ F.map η

private theorem rightInsertion_transport {X : C} (η : 𝟙_ C ⟶ X) :
    F.map ((ρ_ X).inv ≫ (𝟙 X ⊗ₘ η)) ≫ Functor.OplaxMonoidal.δ F X X =
      (ρ_ (F.obj X)).inv ≫ (𝟙 (F.obj X) ⊗ₘ primitivePoint F η) := by
  rw [id_tensorHom, id_tensorHom, F.map_comp, Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← whiskerLeft_comp]
  rfl

private theorem leftInsertion_transport {X : C} (η : 𝟙_ C ⟶ X) :
    F.map ((λ_ X).inv ≫ (η ⊗ₘ 𝟙 X)) ≫ Functor.OplaxMonoidal.δ F X X =
      (λ_ (F.obj X)).inv ≫ (primitivePoint F η ⊗ₘ 𝟙 (F.obj X)) := by
  rw [tensorHom_id, tensorHom_id, F.map_comp, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← comp_whiskerRight]
  rfl

/-- An additive strong monoidal functor sends the primitive equation to the
target primitive equation after its actual inverse tensor comparison. -/
theorem primitiveEquation_transport (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) :
    F.map (primitiveEquation X η) ≫ Functor.OplaxMonoidal.δ F X X =
      primitiveEquation (F.obj X) (primitivePoint F η) := by
  simp only [primitiveEquation, Functor.map_sub, Functor.map_add,
    Preadditive.sub_comp, Preadditive.add_comp]
  rw [rightInsertion_transport F η, leftInsertion_transport F η]
  rfl

variable [HasKernels C] [HasKernels D]

/-- The primitive kernel associated to the categorical primitive equation. -/
def primitives (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) : C :=
  kernel (primitiveEquation X η)

/-- The primitive comparison map is obtained by actual native kernel descent
from the image of the source primitive inclusion. No kernel-preservation premise
is needed to define this map. -/
def primitiveComparison (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) :
    F.obj (primitives X η) ⟶ primitives (F.obj X) (primitivePoint F η) :=
  kernel.lift (primitiveEquation (F.obj X) (primitivePoint F η))
    (F.map (kernel.ι (primitiveEquation X η))) (by
      rw [← primitiveEquation_transport F X η, ← Category.assoc, ← F.map_comp,
        kernel.condition, F.map_zero, zero_comp])

/-- The native primitive comparison followed by target inclusion is the image
of the source primitive inclusion. -/
@[reassoc (attr := simp)]
theorem primitiveComparison_ι (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) :
    primitiveComparison F X η ≫ kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η)) =
      F.map (kernel.ι (primitiveEquation X η)) := kernel.lift_ι _ _ _

/-- Kernel preservation at the source primitive equation gives the primitive
comparison isomorphism through native kernel preservation and postcomposition
by the actual tensor-comparison isomorphism. -/
def primitiveIso (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (primitiveEquation X η) 0) F] :
    F.obj (primitives X η) ≅ primitives (F.obj X) (primitivePoint F η) :=
  PreservesKernel.iso F (primitiveEquation X η) ≪≫
    (kernelCompMono (F.map (primitiveEquation X η)) (Functor.OplaxMonoidal.δ F X X)).symm ≪≫
      kernelIsoOfEq (primitiveEquation_transport F X η)

/-- The forward primitive isomorphism is the already defined native comparison map. -/
theorem primitiveIso_hom (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (primitiveEquation X η) 0) F] :
    (primitiveIso F X η).hom = primitiveComparison F X η := by
  apply (cancel_mono (kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η)))).mp
  rw [primitiveComparison_ι]
  simp only [primitiveIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [kernelIsoOfEq_hom_comp_ι]
  have hk :
      (kernelCompMono (F.map (primitiveEquation X η)) (Functor.OplaxMonoidal.δ F X X)).inv ≫
        kernel.ι (F.map (primitiveEquation X η) ≫ Functor.OplaxMonoidal.δ F X X) =
      kernel.ι (F.map (primitiveEquation X η)) := by
    change kernel.lift _ (kernel.ι (F.map (primitiveEquation X η))) _ ≫ kernel.ι _ = _
    exact kernel.lift_ι _ _ _
  rw [hk, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- The primitive comparison is invertible when the functor preserves precisely
the kernel of the selected source primitive equation. -/
theorem primitiveComparison_isIso (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (primitiveEquation X η) 0) F] :
    IsIso (primitiveComparison F X η) := by
  rw [← primitiveIso_hom F X η]
  infer_instance

/-- A point-preserving comonoid map induces the canonical map between primitive kernels. -/
def primitivesMap {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') : primitives X η ⟶ primitives Y η' :=
  kernel.map (primitiveEquation X η) (primitiveEquation Y η') f (f ⊗ₘ f)
    (primitiveEquation_naturality η η' f hη)

/-- Primitive maps retain the original underlying map after primitive inclusion. -/
@[reassoc (attr := simp)]
theorem primitivesMap_ι {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    primitivesMap η η' f hη ≫ kernel.ι (primitiveEquation Y η') =
      kernel.ι (primitiveEquation X η) ≫ f := kernel.lift_ι _ _ _

/-- The transported chosen point is natural for a map preserving the source points. -/
theorem primitivePoint_naturality {X Y : C}
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (hη : η ≫ f = η') :
    primitivePoint F η ≫ F.map f = primitivePoint F η' := by
  rw [primitivePoint, primitivePoint, Category.assoc, ← F.map_comp, hη]

/-- The native comparison is natural for comonoid maps preserving the chosen points,
without a kernel-preservation hypothesis on the comparison. -/
@[reassoc]
theorem primitiveComparison_naturality {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    F.map (primitivesMap η η' f hη) ≫ primitiveComparison F Y η' =
      primitiveComparison F X η ≫
        primitivesMap (primitivePoint F η) (primitivePoint F η') (F.map f)
          (primitivePoint_naturality F η η' f hη) := by
  apply (cancel_mono (kernel.ι (primitiveEquation (F.obj Y) (primitivePoint F η')))).mp
  rw [Category.assoc, primitiveComparison_ι, ← F.map_comp,
    primitivesMap_ι, F.map_comp, Category.assoc, primitivesMap_ι,
    ← Category.assoc, primitiveComparison_ι]

end CategoryTheory.ComonObj

namespace HomologicalComplex.HomologyCoalgebra.ZeroDifferential

variable {V : Type u} [Category.{v} V] [Preadditive V]
  [CategoryWithHomology V] [HasZeroObject V] [HasFiniteColimits V] [HasKernels V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  [∀ X : V, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : V, PreservesFiniteColimits (tensorRight X)]

local notation "c" => ComplexShape.down ℕ
local notation "Z" => HomologicalComplex.ZeroDifferential.Complexes V c
local notation "Gr" => GradedObject ℕ V
local notation "F" => HomologicalComplex.ZeroDifferential.homologyFunctor V c

/--
The zero-differential category inherits equalizers through its actual equivalence with graded
objects, requiring only kernels in the preadditive base category.
-/
local instance zeroCategoryEqualizers : HasEqualizers Z := by
  let _ : HasEqualizers Gr := Preadditive.hasEqualizers_of_hasKernels
  exact Adjunction.hasLimitsOfShape_of_equivalence
    (HomologicalComplex.ZeroDifferential.gradedEquivalence V c).inverse

/--
The zero-differential preadditive category has kernels through the equalizers supplied by its
graded-object equivalence.
-/
local instance zeroCategoryKernels : HasKernels Z := by infer_instance

/--
Restricted graded homology preserves addition of morphisms by the native degreewise homology-map
addition law.
-/
local instance zeroHomologyAdditive : F.Additive where
  map_add f g := by
    funext n
    exact HomologicalComplex.homologyMap_add f.hom g.hom n

/-- The primitive complex of a zero-differential comonoid is its actual kernel
in the zero-differential category. Its existence requires only kernels in V. -/
def primitiveComplex (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) : Z :=
  CategoryTheory.ComonObj.primitives C η

/-- The homology primitive object uses the actual transported homology coproduct
and the actual transported chosen unit map. -/
def primitiveHomology (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) : Gr :=
  letI : ComonObj (F.obj C) := Functor.obj.instComonObj C F
  CategoryTheory.ComonObj.primitives (F.obj C) (CategoryTheory.ComonObj.primitivePoint F η)

/-- The zero-differential primitive comparison descends from the homology image
of the actual source primitive inclusion. -/
def primitiveHomologyComparison (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    F.obj (primitiveComplex C η) ⟶ primitiveHomology C η :=
  CategoryTheory.ComonObj.primitiveComparison F C η

/-- Zero-differential homology preserves the selected primitive kernel because
it is an actual equivalence, so its primitive comparison is invertible without flatness. -/
def primitiveHomologyIso (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    F.obj (primitiveComplex C η) ≅ primitiveHomology C η :=
  CategoryTheory.ComonObj.primitiveIso F C η

/-- The forward zero-differential primitive isomorphism is the native comparison map. -/
theorem primitiveHomologyIso_hom (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    (primitiveHomologyIso C η).hom = primitiveHomologyComparison C η :=
  CategoryTheory.ComonObj.primitiveIso_hom F C η

/-- Inclusion of the compared primitive is the actual homology image of the source inclusion. -/
@[reassoc (attr := simp)]
theorem primitiveHomologyComparison_ι (C : Z) [ComonObj C] (η : 𝟙_ Z ⟶ C) :
    letI : ComonObj (F.obj C) := Functor.obj.instComonObj C F
    primitiveHomologyComparison C η ≫
      kernel.ι (CategoryTheory.ComonObj.primitiveEquation (F.obj C)
        (CategoryTheory.ComonObj.primitivePoint F η)) =
      F.map (kernel.ι (CategoryTheory.ComonObj.primitiveEquation C η)) :=
  CategoryTheory.ComonObj.primitiveComparison_ι F C η

end HomologicalComplex.HomologyCoalgebra.ZeroDifferential
