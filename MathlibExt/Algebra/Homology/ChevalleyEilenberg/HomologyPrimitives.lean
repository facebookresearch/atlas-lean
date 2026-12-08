/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyCoaugmentation
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Primitive CE homology under Lie maps

Subtracting the two coaugmentation terms from the actual homology
coproduct defines the primitive equation. Lie maps preserve the
coproduct and coaugmentation, so the equation is natural. Native
categorical kernels of its degree components give functors of primitive
homology modules. The native kernel inclusion retains each actual
homology class and its actual induced Lie-map image.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v

namespace ChevalleyEilenberg.HomologyProjectiveFlat

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Gr" => GradedObject ℕ MC

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- The actual left coaugmentation term in the primitive equation. -/
def leftPrimitiveTerm (X : Eligible R) : ((functor R).obj X).X ⟶
    ((functor R).obj X).X ⊗ ((functor R).obj X).X :=
  (λ_ ((functor R).obj X).X).inv ≫ coaugmentation R X ▷ ((functor R).obj X).X

/-- The actual right coaugmentation term in the primitive equation. -/
def rightPrimitiveTerm (X : Eligible R) : ((functor R).obj X).X ⟶
    ((functor R).obj X).X ⊗ ((functor R).obj X).X :=
  (ρ_ ((functor R).obj X).X).inv ≫ ((functor R).obj X).X ◁ coaugmentation R X

/-- The actual homology coproduct minus its two primitive coaugmentation terms. -/
def reducedComul (X : Eligible R) : ((functor R).obj X).X ⟶
    ((functor R).obj X).X ⊗ ((functor R).obj X).X :=
  ComonObj.comul (X := ((functor R).obj X).X) - leftPrimitiveTerm R X - rightPrimitiveTerm R X

/-- Native homology maps of Lie maps preserve the left primitive term. -/
@[reassoc] theorem leftPrimitiveTerm_naturality {X Y : Eligible R} (f : X ⟶ Y) :
    ((functor R).map f).hom ≫ leftPrimitiveTerm R Y =
      leftPrimitiveTerm R X ≫ (((functor R).map f).hom ⊗ₘ ((functor R).map f).hom) := by
  dsimp only [leftPrimitiveTerm]
  rw [← leftUnitor_inv_naturality_assoc]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    coaugmentation_naturality, Category.assoc]

/-- Native homology maps of Lie maps preserve the right primitive term. -/
@[reassoc] theorem rightPrimitiveTerm_naturality {X Y : Eligible R} (f : X ⟶ Y) :
    ((functor R).map f).hom ≫ rightPrimitiveTerm R Y =
      rightPrimitiveTerm R X ≫ (((functor R).map f).hom ⊗ₘ ((functor R).map f).hom) := by
  dsimp only [rightPrimitiveTerm]
  rw [← rightUnitor_inv_naturality_assoc]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    coaugmentation_naturality, Category.assoc]

/-- The actual primitive equation is natural under the actual native homology maps of Lie maps. -/
@[reassoc] theorem reducedComul_naturality {X Y : Eligible R} (f : X ⟶ Y) :
    ((functor R).map f).hom ≫ reducedComul R Y =
      reducedComul R X ≫ (((functor R).map f).hom ⊗ₘ ((functor R).map f).hom) := by
  simp only [reducedComul, Preadditive.comp_sub, Preadditive.sub_comp,
    functor_map_comul, leftPrimitiveTerm_naturality, rightPrimitiveTerm_naturality]

/-- The native categorical kernel representing the primitive equation in a fixed degree. -/
def primitives (X : Eligible R) (n : ℕ) : MC := kernel (reducedComul R X n)

/-- The actual Lie-map image morphism between these native primitive kernels. -/
def primitiveMap {X Y : Eligible R} (f : X ⟶ Y) (n : ℕ) :
    primitives R X n ⟶ primitives R Y n :=
  kernel.map (reducedComul R X n) (reducedComul R Y n) (((functor R).map f).hom n)
    ((((functor R).map f).hom ⊗ₘ ((functor R).map f).hom) n)
    (congrArg (fun g => g n) (reducedComul_naturality R f)).symm

/-- The primitive map retains the actual induced native homology map under the kernel inclusion. -/
@[reassoc (attr := simp)] theorem primitiveMap_ι {X Y : Eligible R} (f : X ⟶ Y) (n : ℕ) :
    primitiveMap R f n ≫ kernel.ι (reducedComul R Y n) =
      kernel.ι (reducedComul R X n) ≫ ((functor R).map f).hom n := by
  simp only [primitiveMap, kernel.map, kernel.lift_ι]

/-- Primitive CE homology in a fixed degree is functorial under Lie maps. -/
def primitiveFunctor (n : ℕ) : Eligible R ⥤ MC where
  obj X := primitives R X n
  map f := primitiveMap R f n
  map_id X := by
    apply (cancel_mono (kernel.ι (reducedComul R X n))).mp
    simp only [primitiveMap_ι, (functor R).map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply (cancel_mono (kernel.ι (reducedComul R _ n))).mp
    simp only [primitiveMap_ι_assoc, primitiveMap_ι, (functor R).map_comp, Category.assoc]

/-- The actual homology modules in a fixed degree form the existing evaluated homology functor. -/
def degreeFunctor (n : ℕ) : Eligible R ⥤ MC :=
  functor R ⋙ Comon.forget Gr ⋙ GradedObject.eval n

/-- Native primitive kernel inclusions form a natural transformation into actual CE homology. -/
def primitiveInclusion (n : ℕ) : primitiveFunctor R n ⟶ degreeFunctor R n where
  app X := kernel.ι (reducedComul R X n)
  naturality X Y f := primitiveMap_ι R f n

/-- An actual homology class satisfying the primitive equation gives its native kernel element. -/
def primitiveOf (X : Eligible R) (n : ℕ) (z : ((functor R).obj X).X n)
    (hz : reducedComul R X n z = 0) : primitives R X n :=
  (ModuleCat.kernelIsoKer (reducedComul R X n)).inv ⟨z, hz⟩

/-- The native primitive element retains the actual homology class under inclusion. -/
@[simp] theorem primitiveOf_ι (X : Eligible R) (n : ℕ) (z : ((functor R).obj X).X n)
    (hz : reducedComul R X n z = 0) :
    kernel.ι (reducedComul R X n) (primitiveOf R X n z hz) = z := by
  exact congrArg (fun g => g ⟨z, hz⟩)
    (ModuleCat.kernelIsoKer_inv_kernel_ι (reducedComul R X n))

/-- Lie maps send an actual primitive class to its actual native induced homology class. -/
theorem primitiveMap_value {X Y : Eligible R} (f : X ⟶ Y) (n : ℕ)
    (z : ((functor R).obj X).X n) (hz : reducedComul R X n z = 0) :
    kernel.ι (reducedComul R Y n) (primitiveMap R f n (primitiveOf R X n z hz)) =
      ((functor R).map f).hom n z := by
  have h := congrArg (fun g => g (primitiveOf R X n z hz)) (primitiveMap_ι R f n)
  simpa only [primitiveOf_ι] using h

end ChevalleyEilenberg.HomologyProjectiveFlat
