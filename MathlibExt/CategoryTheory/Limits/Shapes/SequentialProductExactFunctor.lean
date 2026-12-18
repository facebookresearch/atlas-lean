/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Whiskering

/-!
# Exactness of the original sequential product functor

The objects and maps are the original sequentialProduct and sequentialProductMap.
Their native product projections identify this functor with discrete restriction
followed by the native discrete limit. Exact countable products therefore give
exactness of this ORIGINAL product functor. No exactness of inverse limits is
assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The original tower products and their original coordinate maps form a functor. -/
def sequentialProductFunctor : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj A := sequentialProduct A
  map {A B} α := sequentialProductMap α
  map_id A := by
    change sequentialProductMap (𝟙 A) = 𝟙 (sequentialProduct A)
    exact sequentialProductMap_id A
  map_comp α β := by
    change sequentialProductMap (α ≫ β) = sequentialProductMap α ≫ sequentialProductMap β
    exact (sequentialProductMap_comp α β).symm

instance sequentialProductFunctor_preservesZeroMorphisms :
    (sequentialProductFunctor (C := C)).PreservesZeroMorphisms where
  map_zero A B := by
    change sequentialProductMap (0 : A ⟶ B) = (0 : sequentialProduct A ⟶ sequentialProduct B)
    apply Pi.hom_ext
    intro n
    rw [sequentialProductMap_π, zero_comp]
    change Pi.π (fun n : ℕ => A.obj (op n)) n ≫ 0 = 0
    exact comp_zero

local notation "ι" => Discrete.functor (fun n : ℕ => op n)

/-- This is the native discrete restriction and limit, not an inverse-limit functor. -/
abbrev sequentialDiscreteProductFunctor : (ℕᵒᵖ ⥤ C) ⥤ C :=
  (Functor.whiskeringLeft (Discrete ℕ) ℕᵒᵖ C).obj ι ⋙ lim (J := Discrete ℕ) (C := C)

/-- The original discrete object family is the actual restriction of the same tower. -/
def sequentialDiscreteDiagramIso (A : ℕᵒᵖ ⥤ C) :
    Discrete.functor (fun n : ℕ => A.obj (op n)) ≅ ι ⋙ A :=
  Discrete.natIso (fun _ => Iso.refl _)

/-- The native discrete-diagram Iso gives the original product-point comparison. -/
def sequentialProductDiscreteIso (A : ℕᵒᵖ ⥤ C) :
    sequentialProduct A ≅ sequentialDiscreteProductFunctor.obj A :=
  (lim (J := Discrete ℕ) (C := C)).mapIso (sequentialDiscreteDiagramIso A)

/-- The comparison retains the original chosen-product projection at every natural index. -/
@[reassoc]
theorem sequentialProductDiscreteIso_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialProductDiscreteIso A).hom ≫ limit.π (ι ⋙ A) (Discrete.mk n) =
      Pi.π (fun n : ℕ => A.obj (op n)) n := by
  change limMap (sequentialDiscreteDiagramIso A).hom ≫
    limit.π (ι ⋙ A) (Discrete.mk n) = _
  rw [limMap_π]
  change Pi.π (fun n : ℕ => A.obj (op n)) n ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Both actual product maps commute with the same native comparison. -/
theorem sequentialProductDiscreteIso_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialProductMap α ≫ (sequentialProductDiscreteIso B).hom =
      (sequentialProductDiscreteIso A).hom ≫ sequentialDiscreteProductFunctor.map α := by
  change sequentialProductMap α ≫ (sequentialProductDiscreteIso B).hom =
    (sequentialProductDiscreteIso A).hom ≫ limMap (Functor.whiskerLeft ι α)
  apply limit.hom_ext
  intro n
  cases n with
  | mk n =>
      change (sequentialProductMap α ≫ (sequentialProductDiscreteIso B).hom) ≫
          limit.π (ι ⋙ B) (Discrete.mk n) =
        ((sequentialProductDiscreteIso A).hom ≫ limMap (Functor.whiskerLeft ι α)) ≫
          limit.π (ι ⋙ B) (Discrete.mk n)
      rw [Category.assoc, sequentialProductDiscreteIso_π, sequentialProductMap_π,
        Category.assoc, limMap_π]
      change Pi.π (fun n : ℕ => A.obj (op n)) n ≫ α.app (op n) =
        (sequentialProductDiscreteIso A).hom ≫
          (limit.π (ι ⋙ A) (Discrete.mk n) ≫ α.app (op n))
      rw [← Category.assoc, sequentialProductDiscreteIso_π]

/-- The original sequential product functor is naturally the native exact discrete product. -/
def sequentialProductDiscreteNatIso : sequentialProductFunctor (C := C) ≅
    sequentialDiscreteProductFunctor :=
  NatIso.ofComponents (fun A => by
    change sequentialProduct A ≅ sequentialDiscreteProductFunctor.obj A
    exact sequentialProductDiscreteIso A) (by
      intro A B α
      change sequentialProductMap α ≫ (sequentialProductDiscreteIso B).hom =
        (sequentialProductDiscreteIso A).hom ≫ sequentialDiscreteProductFunctor.map α
      exact sequentialProductDiscreteIso_naturality α)

instance sequentialProductFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (sequentialProductFunctor (C := C)) := by
  letI : PreservesFiniteLimits ((Functor.whiskeringLeft (Discrete ℕ) ℕᵒᵖ C).obj ι) :=
    ⟨fun _ => inferInstance⟩
  letI : PreservesFiniteLimits (sequentialDiscreteProductFunctor (C := C)) := by
    infer_instance
  exact preservesFiniteLimits_of_natIso sequentialProductDiscreteNatIso.symm

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- Exactness of only the countable discrete products earns exactness of the original functor. -/
instance sequentialProductFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (sequentialProductFunctor (C := C)) := by
  letI : PreservesFiniteColimits ((Functor.whiskeringLeft (Discrete ℕ) ℕᵒᵖ C).obj ι) :=
    ⟨fun _ => inferInstance⟩
  letI : PreservesFiniteColimits (sequentialDiscreteProductFunctor (C := C)) := by
    infer_instance
  exact preservesFiniteColimits_of_natIso sequentialProductDiscreteNatIso.symm

/-- The original products of a short exact tower sequence are short exact. -/
theorem sequentialProduct_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (S.map sequentialProductFunctor).ShortExact :=
  hS.map_of_exact sequentialProductFunctor

end ExactProducts

end CategoryTheory.Limits
