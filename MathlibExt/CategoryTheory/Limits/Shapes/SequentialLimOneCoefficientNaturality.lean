/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Functor and coefficient naturality of sequential lim¹

The existing sequential lim¹ is the cokernel of the actual signed tower
difference. Its coefficient comparison is natural in tower maps and
coefficient transformations. Preservation of the countable product earns
an isomorphism of the two functors, without setting lim¹ to zero or
assuming an inverse-limit outcome. The tensor applications supply the
preservation hypotheses from actual finite-projective coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite

universe uC vC uD vD

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {A B : ℕᵒᵖ ⥤ C}

/-- The canonical lim¹ coefficient comparison preserves actual maps of
towers, through their original product and cokernel maps. -/
@[reassoc]
theorem sequentialLimOneComparison_naturality (α : A ⟶ B) :
    F.map (sequentialLimOneMap α) ≫ sequentialLimOneComparison F B =
      sequentialLimOneComparison F A ≫
        sequentialLimOneMap (Functor.whiskerRight α F) := by
  apply (cancel_epi (F.map (sequentialLimOneπ A))).1
  rw [← Category.assoc, ← F.map_comp, sequentialLimOneπ_comp_map, F.map_comp,
    Category.assoc, map_sequentialLimOneπ_comp_comparison,
    map_sequentialLimOneπ_comp_comparison_assoc, sequentialLimOneπ_comp_map,
    sequentialProductMap_piComparison_assoc]

/-- The existing product comparison is natural in coefficient functors,
with the actual component transformation on every tower object. -/
@[reassoc]
theorem sequentialProductComparison_transformation {G : C ⥤ D}
    (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    τ.app (sequentialProduct A) ≫ piComparison G (fun n : ℕ => A.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerLeft A τ) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, piComparison_π, Category.assoc, sequentialProductMap_π,
    ← Category.assoc, piComparison_π]
  exact (τ.naturality (Pi.π (fun n : ℕ => A.obj (op n)) n)).symm

/-- The canonical lim¹ comparison also preserves coefficient
transformations, with no invertibility premise on the transformation. -/
@[reassoc]
theorem sequentialLimOneComparison_transformation {G : C ⥤ D}
    [G.Additive] [PreservesFiniteColimits G] (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    τ.app (sequentialLimOne A) ≫ sequentialLimOneComparison G A =
      sequentialLimOneComparison F A ≫
        sequentialLimOneMap (Functor.whiskerLeft A τ) := by
  apply (cancel_epi (F.map (sequentialLimOneπ A))).1
  rw [← Category.assoc, τ.naturality, Category.assoc,
    map_sequentialLimOneπ_comp_comparison,
    map_sequentialLimOneπ_comp_comparison_assoc, sequentialLimOneπ_comp_map,
    sequentialProductComparison_transformation_assoc]

/-- The existing actual lim¹ comparison assembles as a transformation of
functors on the whole category of inverse towers. -/
def sequentialLimOneCoefficientNat :
    sequentialLimOneFunctor (C := C) ⋙ F ⟶
      (whiskeringRight (ℕᵒᵖ) C D).obj F ⋙ sequentialLimOneFunctor (C := D) where
  app A := sequentialLimOneComparison F A
  naturality A B α := sequentialLimOneComparison_naturality F α

variable [PreservesLimitsOfShape (Discrete ℕ) F]

/-- Product preservation earns the functor isomorphism from the existing
actual coefficient comparison, not an assumed lim¹ isomorphism. -/
def sequentialLimOneCoefficientNatIso :
    sequentialLimOneFunctor (C := C) ⋙ F ≅
      (whiskeringRight (ℕᵒᵖ) C D).obj F ⋙ sequentialLimOneFunctor (C := D) :=
  NatIso.ofComponents (sequentialLimOneFunctorIso F)
    (fun A B α => sequentialLimOneComparison_naturality F α)

/-- The functor isomorphism retains the same actual coefficient map. -/
@[simp]
theorem sequentialLimOneCoefficientNatIso_hom :
    (sequentialLimOneCoefficientNatIso F).hom = sequentialLimOneCoefficientNat F := by
  apply NatTrans.ext
  funext A
  rfl

/-- The earned inverse retains the same coefficient square, with no
inverse for the coefficient transformation itself. -/
@[reassoc]
theorem sequentialLimOneCoefficient_inverse_transformation {G : C ⥤ D}
    [G.Additive] [PreservesFiniteColimits G]
    [PreservesLimitsOfShape (Discrete ℕ) G] (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    ((sequentialLimOneCoefficientNatIso F).app A).inv ≫ τ.app (sequentialLimOne A) =
      sequentialLimOneMap (Functor.whiskerLeft A τ) ≫
        ((sequentialLimOneCoefficientNatIso G).app A).inv := by
  apply (cancel_epi ((sequentialLimOneCoefficientNatIso F).app A).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change τ.app (sequentialLimOne A) =
    sequentialLimOneComparison F A ≫ sequentialLimOneMap (Functor.whiskerLeft A τ) ≫ _
  rw [← sequentialLimOneComparison_transformation_assoc, Category.assoc]
  change τ.app (sequentialLimOne A) =
    τ.app (sequentialLimOne A) ≫
      ((sequentialLimOneCoefficientNatIso G).app A).hom ≫
        ((sequentialLimOneCoefficientNatIso G).app A).inv
  rw [Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Limits
