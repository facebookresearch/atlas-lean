/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coefficient comparison for the original sequential product difference

The native product comparison commutes with the original identity-minus-shift
map for every additive coefficient functor. Product preservation is not needed
for the map or its square. Tower morphisms, coefficient transformations and
composition retain the original product projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD uE vE

namespace CategoryTheory.Limits.SequentialRoos

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (H : C ⥤ D) [H.Additive] (A : ℕᵒᵖ ⥤ C)

/-- The native comparison of the actual chosen tower products. -/
abbrev productComparison : H.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ H) :=
  piComparison H (fun m : ℕ => A.obj (op m))

/-- Each comparison coordinate is the image of the same original product projection. -/
@[reassoc]
theorem productComparison_π (m : ℕ) :
    productComparison H A ≫ Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m =
      H.map (Pi.π (fun m : ℕ => A.obj (op m)) m) :=
  piComparison_comp_π H _ m

/-- The original product differences commute before any product-preservation premise. -/
@[reassoc]
theorem productComparison_difference :
    H.map (sequentialDifference A) ≫ productComparison H A =
      productComparison H A ≫ sequentialDifference (A ⋙ H) := by
  apply Pi.hom_ext
  intro m
  calc
    (H.map (sequentialDifference A) ≫ productComparison H A) ≫
        Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m =
      H.map (sequentialDifference A ≫ Pi.π (fun m : ℕ => A.obj (op m)) m) := by
        rw [Category.assoc, productComparison_π, H.map_comp]
    _ = H.map (Pi.π (fun m : ℕ => A.obj (op m)) m) -
        H.map (Pi.π (fun m : ℕ => A.obj (op m)) (m + 1)) ≫
          H.map (A.map (homOfLE (Nat.le_succ m)).op) := by
        rw [sequentialDifference_π, H.map_sub, H.map_comp]
    _ = productComparison H A ≫
        (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m -
          Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) (m + 1) ≫
            (A ⋙ H).map (homOfLE (Nat.le_succ m)).op) := by
        rw [Preadditive.comp_sub, productComparison_π, ← Category.assoc,
          productComparison_π] <;> rfl
    _ = (productComparison H A ≫ sequentialDifference (A ⋙ H)) ≫
        Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m := by
        rw [Category.assoc, sequentialDifference_π]

variable {A} {B : ℕᵒᵖ ⥤ C}

/-- Actual tower coefficient maps preserve the original comparison square. -/
@[reassoc]
theorem productComparison_naturality (α : A ⟶ B) :
    H.map (sequentialProductMap α) ≫ productComparison H B =
      productComparison H A ≫ sequentialProductMap (Functor.whiskerRight α H) := by
  apply Pi.hom_ext
  intro m
  rw [Category.assoc, productComparison_π, ← H.map_comp,
    sequentialProductMap_π, H.map_comp, Category.assoc, sequentialProductMap_π,
    ← Category.assoc, productComparison_π] <;> rfl

section Transformation

variable {H} {J : C ⥤ D} [J.Additive]

/-- Noninvertible transformations of coefficient functors preserve the actual product map. -/
@[reassoc]
theorem productComparison_transformation (τ : H ⟶ J) (A : ℕᵒᵖ ⥤ C) :
    τ.app (sequentialProduct A) ≫ productComparison J A =
      productComparison H A ≫ sequentialProductMap (Functor.whiskerLeft A τ) := by
  apply Pi.hom_ext
  intro m
  rw [Category.assoc, productComparison_π, Category.assoc, sequentialProductMap_π,
    ← Category.assoc, productComparison_π]
  exact (τ.naturality (Pi.π (fun m : ℕ => A.obj (op m)) m)).symm

end Transformation

/-- The comparison of the identity coefficient functor is the original identity map. -/
theorem productComparison_id (A : ℕᵒᵖ ⥤ C) :
    productComparison (𝟭 C) A = 𝟙 (sequentialProduct A) := by
  apply Pi.hom_ext
  intro m
  change productComparison (𝟭 C) A ≫ Pi.π (fun n : ℕ => A.obj (op n)) m =
    𝟙 (sequentialProduct A) ≫ Pi.π (fun n : ℕ => A.obj (op n)) m
  erw [Category.id_comp]
  exact productComparison_π (𝟭 C) A m

section Composition

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [HasCountableProducts E]
    (J : D ⥤ E) [J.Additive]

/-- Comparison for a composite functor is the composition of the actual two comparisons. -/
@[reassoc]
theorem productComparison_comp (A : ℕᵒᵖ ⥤ C) :
    productComparison (H ⋙ J) A =
      J.map (productComparison H A) ≫ productComparison J (A ⋙ H) := by
  apply Pi.hom_ext
  intro m
  calc
    productComparison (H ⋙ J) A ≫
        Pi.π (fun m : ℕ => (A ⋙ H ⋙ J).obj (op m)) m =
      (H ⋙ J).map (Pi.π (fun m : ℕ => A.obj (op m)) m) :=
        productComparison_π _ _ m
    _ = J.map (H.map (Pi.π (fun m : ℕ => A.obj (op m)) m)) := rfl
    _ = J.map (productComparison H A ≫
        Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m) :=
        congrArg J.map (productComparison_π H A m).symm
    _ = (J.map (productComparison H A) ≫ productComparison J (A ⋙ H)) ≫
        Pi.π (fun m : ℕ => (A ⋙ H ⋙ J).obj (op m)) m := by
        rw [J.map_comp, Category.assoc]
        change J.map (productComparison H A) ≫
            J.map (Pi.π (fun m : ℕ => (A ⋙ H).obj (op m)) m) =
          J.map (productComparison H A) ≫
            (productComparison J (A ⋙ H) ≫
              Pi.π (fun m : ℕ => ((A ⋙ H) ⋙ J).obj (op m)) m)
        rw [productComparison_π]

end Composition

/-- Preservation of just this original product makes its canonical comparison invertible. -/
theorem productComparison_isIso (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m))) H] :
    IsIso (productComparison H A) := by
  change IsIso (piComparison H (fun m : ℕ => A.obj (op m)))
  infer_instance

end CategoryTheory.Limits.SequentialRoos
