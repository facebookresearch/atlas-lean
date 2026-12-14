/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitProjection.Bicomplex
public import MathlibExt.Algebra.Homology.TotalComplexDownNat
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Original finite-fibre total coordinates of the split-projection grid

The actual native total uses the finite fibres of `(p,q) ↦ p+q` and its
original summand inclusions. Its horizontal differential has sign one; its
vertical differential has sign `(-1)^p`. On the degree-two cell this gives
the original two routes with a minus sign on the vertical route.

The second summand is inserted into these actual fibres before any homology
or page coordinate is taken. Its naturality follows from the same original
bicomplex map and the native total inclusion law. No total isomorphism or
preservation of an infinite coproduct is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u v

namespace HomologicalComplex₂.SplitProjection

variable {C : Type u} [Category.{v} C] [Abelian C] (A B : C)

/-- The original horizontal input in total degree one has the actual projector differential. -/
@[reassoc]
theorem grid_total_horizontal_one :
    (grid A B).ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫
        ((grid A B).total (ComplexShape.down ℕ)).d 1 0 =
      biprod.firstProjector A B ≫
        (grid A B).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl := by
  let K := grid A B
  change K.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫
    (K.D₁ (ComplexShape.down ℕ) 1 0 + K.D₂ (ComplexShape.down ℕ) 1 0) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
  rw [K.d₁_eq (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 0 rfl,
    K.d₂_eq_zero (ComplexShape.down ℕ) 1 0 0 (by
      rw [ChainComplex.next_nat_zero]
      decide)]
  simp [K, ComplexShape.ε₁, grid_d_one_zero, columnProjection_f_zero]

/-- The original vertical input in total degree one has the same projector differential. -/
@[reassoc]
theorem grid_total_vertical_one :
    (grid A B).ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫
        ((grid A B).total (ComplexShape.down ℕ)).d 1 0 =
      biprod.firstProjector A B ≫
        (grid A B).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl := by
  let K := grid A B
  change K.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫
    (K.D₁ (ComplexShape.down ℕ) 1 0 + K.D₂ (ComplexShape.down ℕ) 1 0) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
  rw [K.d₁_eq_zero (ComplexShape.down ℕ) 0 1 0 (by
      rw [ChainComplex.next_nat_zero]
      decide),
    K.d₂_eq (ComplexShape.down ℕ) 0
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 rfl]
  simp [K, ComplexShape.ε₂, ComplexShape.ε_down_ℕ, grid_X_zero, column_d_one_zero]

/-- The original degree-two total input retains the native negative vertical sign. -/
@[reassoc]
theorem grid_total_one_one :
    (grid A B).ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
        ((grid A B).total (ComplexShape.down ℕ)).d 2 1 =
      biprod.firstProjector A B ≫
          (grid A B).ιTotal (ComplexShape.down ℕ) 0 1 1 rfl -
        biprod.firstProjector A B ≫
          (grid A B).ιTotal (ComplexShape.down ℕ) 1 0 1 rfl := by
  let K := grid A B
  change K.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
    (K.D₁ (ComplexShape.down ℕ) 2 1 + K.D₂ (ComplexShape.down ℕ) 2 1) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
  rw [K.d₁_eq (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 1 rfl,
    K.d₂_eq (ComplexShape.down ℕ) 1
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 rfl]
  simp [K, ComplexShape.ε₁, ComplexShape.ε₂, ComplexShape.ε_down_ℕ,
    grid_d_one_zero, columnProjection_f_one, grid_X_one, column_d_one_zero, sub_eq_add_neg]

/-- The original second summand is mapped into the native finite-fibre total object. -/
def secondTotalInput (p q : Fin 2) :
    B ⟶ ((grid A B).total (ComplexShape.down ℕ)).X (p.val + q.val) :=
  (biprod.inr : B ⟶ A ⊞ B) ≫ (gridCellIso A B p q).inv ≫
    (grid A B).ιTotal (ComplexShape.down ℕ) p.val q.val (p.val + q.val) rfl

variable {A B} {A' B' : C}

/-- The native total map carries the original second-summand input by the second component. -/
@[reassoc]
theorem secondTotalInput_naturality (f : A ⟶ A') (g : B ⟶ B') (p q : Fin 2) :
    secondTotalInput A B p q ≫
        (total.map (gridMap f g) (ComplexShape.down ℕ)).f (p.val + q.val) =
      g ≫ secondTotalInput A' B' p q := by
  dsimp only [secondTotalInput]
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map,
    gridCellIso_inv_naturality_assoc, biprod.inr_map_assoc]

end HomologicalComplex₂.SplitProjection
