/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleAdjacentTower
public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleObstruction

/-!
# The original near-cycle obstruction map through the successor comparison

The next-offset tower map followed by the inverse canonical successor
comparison is exactly the existing adjacent obstruction map. The original
product quotient gives its projection formula, and coefficient compatibility
holds before and after the successor comparison. No adjacent monicity or
Cartan--Eilenberg convergence statement is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasKernels C] [HasCokernels C] [HasCountableProducts C]
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The actual next-offset tower map followed by the earned inverse comparison. -/
abbrev obstructionAdjacentViaSuccessor (p n : ℤ) :
    obstruction F (p + 1) n ⟶ obstruction F p n :=
  sequentialLimOneMap (towerAdjacentMap F p n) ≫
    (sequentialLimOneSuccessorIso (tower F p n)).inv

/-- This composite is the existing obstruction map, not another choice of it. -/
theorem obstructionAdjacentViaSuccessor_eq (p n : ℤ) :
    obstructionAdjacentViaSuccessor F p n = obstructionAdjacent F p n := by
  change sequentialLimOneMap (towerAdjacentMap F p n) ≫
      (sequentialLimOneSuccessorIso (tower F p n)).inv =
    sequentialLimOneMap (towerMap F p (p + 1) (by omega) n)
  rw [← sequentialLimOneSuccessorTransition_map, ← sequentialLimOneMap_comp,
    towerAdjacentMap_transition]

@[reassoc (attr := simp)]
theorem obstructionAdjacentViaSuccessor_π (p n : ℤ) :
    obstructionπ F (p + 1) n ≫ obstructionAdjacentViaSuccessor F p n =
      sequentialProductMap (towerAdjacentMap F p n) ≫
        sequentialSuccessorSection (tower F p n) ≫ obstructionπ F p n := by
  simp only [obstructionAdjacentViaSuccessor, obstructionπ, Category.assoc,
    sequentialLimOneπ_comp_map_assoc, sequentialLimOneπ_comp_map,
    sequentialLimOneSuccessorIso_inv_π]

/-- The original adjacent map has the same actual next-offset quotient formula. -/
theorem obstructionAdjacent_successor_π (p n : ℤ) :
    obstructionπ F (p + 1) n ≫ obstructionAdjacent F p n =
      sequentialProductMap (towerAdjacentMap F p n) ≫
        sequentialSuccessorSection (tower F p n) ≫ obstructionπ F p n := by
  rw [← obstructionAdjacentViaSuccessor_eq]
  exact obstructionAdjacentViaSuccessor_π F p n

/-- The original same-offset and successor product maps agree on the quotient. -/
theorem obstructionAdjacent_products_π (p n : ℤ) :
    sequentialProductMap (towerMap F p (p + 1) (by omega) n) ≫ obstructionπ F p n =
      sequentialProductMap (towerAdjacentMap F p n) ≫
        sequentialSuccessorSection (tower F p n) ≫ obstructionπ F p n := by
  calc
    _ = obstructionπ F (p + 1) n ≫ obstructionAdjacent F p n :=
      (obstructionPieceMap_π F p (p + 1) (by omega) n).symm
    _ = _ := obstructionAdjacent_successor_π F p n

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- Coefficients commute with the actual next-offset map before comparison. -/
theorem obstructionAdjacent_successor_coefficient (τ : F ⟶ G) (p n : ℤ) :
    obstructionMap τ (p + 1) n ≫ sequentialLimOneMap (towerAdjacentMap G p n) =
      sequentialLimOneMap (towerAdjacentMap F p n) ≫
        sequentialLimOneMap (sequentialSuccessorMap (towerCoefficientMap τ p n)) := by
  change sequentialLimOneMap (towerCoefficientMap τ (p + 1) n) ≫
      sequentialLimOneMap (towerAdjacentMap G p n) =
    sequentialLimOneMap (towerAdjacentMap F p n) ≫
      sequentialLimOneMap (sequentialSuccessorMap (towerCoefficientMap τ p n))
  rw [← sequentialLimOneMap_comp, ← sequentialLimOneMap_comp]
  exact congrArg (fun a : tower F (p + 1) n ⟶ sequentialSuccessorTower (tower G p n) =>
    sequentialLimOneMap a) (towerAdjacentMap_coefficient τ p n)

/-- Coefficient compatibility follows through the actual inverse comparison. -/
theorem obstructionAdjacentViaSuccessor_coefficient (τ : F ⟶ G) (p n : ℤ) :
    obstructionAdjacentViaSuccessor F p n ≫ obstructionMap τ p n =
      obstructionMap τ (p + 1) n ≫ obstructionAdjacentViaSuccessor G p n := by
  change (sequentialLimOneMap (towerAdjacentMap F p n) ≫
      (sequentialLimOneSuccessorIso (tower F p n)).inv) ≫
      sequentialLimOneMap (towerCoefficientMap τ p n) =
    sequentialLimOneMap (towerCoefficientMap τ (p + 1) n) ≫
      (sequentialLimOneMap (towerAdjacentMap G p n) ≫
        (sequentialLimOneSuccessorIso (tower G p n)).inv)
  calc
    _ = sequentialLimOneMap (towerAdjacentMap F p n) ≫
        ((sequentialLimOneSuccessorIso (tower F p n)).inv ≫
          sequentialLimOneMap (towerCoefficientMap τ p n)) := Category.assoc _ _ _
    _ = sequentialLimOneMap (towerAdjacentMap F p n) ≫
        (sequentialLimOneMap (sequentialSuccessorMap (towerCoefficientMap τ p n)) ≫
          (sequentialLimOneSuccessorIso (tower G p n)).inv) := by
      rw [← sequentialLimOneSuccessorIso_inv_naturality]
    _ = (sequentialLimOneMap (towerAdjacentMap F p n) ≫
        sequentialLimOneMap (sequentialSuccessorMap (towerCoefficientMap τ p n))) ≫
          (sequentialLimOneSuccessorIso (tower G p n)).inv := (Category.assoc _ _ _).symm
    _ = (sequentialLimOneMap (towerCoefficientMap τ (p + 1) n) ≫
        sequentialLimOneMap (towerAdjacentMap G p n)) ≫
          (sequentialLimOneSuccessorIso (tower G p n)).inv := by
      rw [← obstructionAdjacent_successor_coefficient]
    _ = _ := Category.assoc _ _ _

end CochainComplex.DecreasingDiagram
