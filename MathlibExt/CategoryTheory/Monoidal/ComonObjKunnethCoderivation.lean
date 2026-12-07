/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunnethFunctor
public import MathlibExt.CategoryTheory.Monoidal.SignedCoderivationFunctor

/-!
# Coderivations received by a local Künneth comparison

An additive lax monoidal functor sends an odd square-zero
coderivation to a coderivation of its locally constructed image
coalgebra. The proof uses the actual tensor comparison, its
naturality and cancellation of that comparison. In homology, the
input is a chain endomorphism commuting with the primary chain
differential; no map on homology is chosen independently.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.SignedCoderivation
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.ComonObj.LaxImage

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]

/-- The signed image tensor endomorphism commutes with the forward Künneth comparison. -/
theorem tensorEnd_comparison {X : C} (γ d : X ⟶ X) :
    tensorEnd (F.map γ) (F.map d) ≫ μ F X X =
      μ F X X ≫ F.map (tensorEnd γ d) := by
  simp only [tensorEnd, Preadditive.add_comp, F.map_add, Preadditive.comp_add]
  rw [← F.map_id X, μ_natural, μ_natural]

/-- A square-zero source endomorphism gives a square-zero image endomorphism. -/
theorem boundary_square {X : C} (d : X ⟶ X) (h : d ≫ d = 0) :
    F.map d ≫ F.map d = 0 := SignedCoderivation.map_square F d h

/-- A source parity involution remains an involution after passing through the functor. -/
theorem parity_square {X : C} (γ : X ⟶ X) (h : γ ≫ γ = 𝟙 X) :
    F.map γ ≫ F.map γ = 𝟙 (F.obj X) := SignedCoderivation.map_involution F γ h

/-- Source anticommutation is preserved by the actual functor image. -/
theorem boundary_odd {X : C} (γ d : X ⟶ X) (h : γ ≫ d = -(d ≫ γ)) :
    F.map γ ≫ F.map d = -(F.map d ≫ F.map γ) := SignedCoderivation.map_odd F γ d h

variable (X : C) [ComonObj X] [IsIso (ε F)] [IsIso (μ F X X)]

/-- A source boundary that kills the counit kills the actual inverse-unit image counit. -/
theorem boundary_counit (d : X ⟶ X) (h : d ≫ ComonObj.counit (X := X) = 0) :
    F.map d ≫ counit F X = 0 := by
  simp only [counit, ← F.map_comp_assoc, h, F.map_zero, zero_comp]

/-- The coderivation law follows by cancelling the actual local tensor comparison. -/
theorem boundary_comul (γ d : X ⟶ X)
    (h : d ≫ ComonObj.comul (X := X) = ComonObj.comul (X := X) ≫ tensorEnd γ d) :
    F.map d ≫ comul F X = comul F X ≫ tensorEnd (F.map γ) (F.map d) := by
  apply (cancel_mono (μ F X X)).mp
  calc
    _ = F.map (d ≫ ComonObj.comul (X := X)) := by
      rw [Category.assoc, comul_tensorator, ← F.map_comp]
    _ = F.map (ComonObj.comul (X := X)) ≫ F.map (tensorEnd γ d) := by
      rw [h, F.map_comp]
    _ = comul F X ≫ μ F X X ≫ F.map (tensorEnd γ d) := by
      rw [comul_tensorator_assoc]
    _ = _ := by rw [← tensorEnd_comparison, ← Category.assoc]

/-- The signed tensor differential on the received carrier is square-zero. -/
theorem tensorBoundary_square (γ d : X ⟶ X)
    (hdd : d ≫ d = 0) (hodd : γ ≫ d = -(d ≫ γ)) :
    tensorEnd (F.map γ) (F.map d) ≫ tensorEnd (F.map γ) (F.map d) = 0 :=
  SignedCoderivation.map_tensorEnd_square F γ d hdd hodd

variable [IsIso (μ F X (X ⊗ X))]

/-- The actual constructed image comonoid counit is annihilated by the received coderivation. -/
theorem comonObj_boundary_counit (d : X ⟶ X)
    (h : d ≫ ComonObj.counit (X := X) = 0) :
    letI : ComonObj (F.obj X) := comonObj F X
    F.map d ≫ ComonObj.counit (X := F.obj X) = 0 := boundary_counit F X d h

/-- The actual constructed image comonoid has the received signed coderivation law. -/
theorem comonObj_boundary_comul (γ d : X ⟶ X)
    (h : d ≫ ComonObj.comul (X := X) = ComonObj.comul (X := X) ≫ tensorEnd γ d) :
    letI : ComonObj (F.obj X) := comonObj F X
    F.map d ≫ ComonObj.comul (X := F.obj X) =
      ComonObj.comul (X := F.obj X) ≫ tensorEnd (F.map γ) (F.map d) :=
  boundary_comul F X γ d h

end CategoryTheory.ComonObj.LaxImage
