/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne

/-!
# Sequential obstruction objects of actual near-cycle towers

The existing sequential difference cokernel is applied to each near-cycle
tower. Filtration inclusions and coefficient transformations give its actual
maps, with their original product and quotient projection laws. The resulting
coefficient square commutes by functoriality of that same cokernel.

No new limit-one model is introduced. Identification with a right-derived
limit, and monicity of an adjacent obstruction map, remain separate results.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasKernels C] [HasCokernels C] [HasCountableProducts C]
  {F G H : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The actual sequential difference cokernel of the near-cycle tower. -/
abbrev obstruction (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) : C :=
  sequentialLimOne (tower F p n)

/-- The original product quotient defining the obstruction object. -/
abbrev obstructionπ (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    sequentialProduct (tower F p n) ⟶ obstruction F p n :=
  sequentialLimOneπ (tower F p n)

/-- Inclusion of filtration pieces induces the existing sequential lim-one map. -/
abbrev obstructionPieceMap (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)
    (p q : ℤ) (hpq : p ≤ q) (n : ℤ) : obstruction F q n ⟶ obstruction F p n :=
  sequentialLimOneMap (towerMap F p q hpq n)

/-- The adjacent map is the actual inclusion-induced obstruction map. -/
abbrev obstructionAdjacent (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    obstruction F (p + 1) n ⟶ obstruction F p n :=
  obstructionPieceMap F p (p + 1) (by omega) n

/-- An original coefficient transformation induces the native cokernel map. -/
abbrev obstructionMap (τ : F ⟶ G) (p n : ℤ) : obstruction F p n ⟶ obstruction G p n :=
  sequentialLimOneMap (towerCoefficientMap τ p n)

@[reassoc (attr := simp)]
theorem difference_obstructionπ (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    sequentialDifference (tower F p n) ≫ obstructionπ F p n = 0 :=
  sequentialDifference_comp_limOneπ (tower F p n)

@[reassoc (attr := simp)]
theorem obstructionMap_π (τ : F ⟶ G) (p n : ℤ) :
    obstructionπ F p n ≫ obstructionMap τ p n =
      sequentialProductMap (towerCoefficientMap τ p n) ≫ obstructionπ G p n :=
  sequentialLimOneπ_comp_map _

@[reassoc (attr := simp)]
theorem obstructionPieceMap_π (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)
    (p q : ℤ) (hpq : p ≤ q) (n : ℤ) :
    obstructionπ F q n ≫ obstructionPieceMap F p q hpq n =
      sequentialProductMap (towerMap F p q hpq n) ≫ obstructionπ F p n :=
  sequentialLimOneπ_comp_map _

@[simp]
theorem obstructionPieceMap_self (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    obstructionPieceMap F p p le_rfl n = 𝟙 _ := by
  simp only [obstructionPieceMap, towerMap_self, sequentialLimOneMap_id]

@[reassoc]
theorem obstructionPieceMap_comp (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)
    (p q t : ℤ) (hpq : p ≤ q) (hqt : q ≤ t) (n : ℤ) :
    obstructionPieceMap F q t hqt n ≫ obstructionPieceMap F p q hpq n =
      obstructionPieceMap F p t (hpq.trans hqt) n := by
  change sequentialLimOneMap (towerMap F q t hqt n) ≫
      sequentialLimOneMap (towerMap F p q hpq n) =
    sequentialLimOneMap (towerMap F p t (hpq.trans hqt) n)
  rw [← sequentialLimOneMap_comp, towerMap_comp]

@[simp]
theorem obstructionMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    obstructionMap (𝟙 F) p n = 𝟙 _ := by
  simp only [obstructionMap, towerCoefficientMap_id, sequentialLimOneMap_id]

@[reassoc]
theorem obstructionMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p n : ℤ) :
    obstructionMap (τ ≫ σ) p n = obstructionMap τ p n ≫ obstructionMap σ p n := by
  simp only [obstructionMap, towerCoefficientMap_comp, sequentialLimOneMap_comp]

/-- The actual coefficient square on obstruction objects commutes. -/
theorem obstructionMap_piece (τ : F ⟶ G) (p q : ℤ) (hpq : p ≤ q) (n : ℤ) :
    obstructionPieceMap F p q hpq n ≫ obstructionMap τ p n =
      obstructionMap τ q n ≫ obstructionPieceMap G p q hpq n := by
  change sequentialLimOneMap (towerMap F p q hpq n) ≫
      sequentialLimOneMap (towerCoefficientMap τ p n) =
    sequentialLimOneMap (towerCoefficientMap τ q n) ≫
      sequentialLimOneMap (towerMap G p q hpq n)
  rw [← sequentialLimOneMap_comp, ← sequentialLimOneMap_comp]
  exact congrArg (fun a : tower F q n ⟶ tower G p n => sequentialLimOneMap a)
    (towerMap_coefficient τ p q hpq n)

/-- The existing sequential lim-one functor applied to the original near-cycle
tower functor; its identity and composition laws are inherited. -/
def obstructionFunctor (p n : ℤ) : (ℤᵒᵖ ⥤ CochainComplex C ℤ) ⥤ C :=
  towerFunctor p n ⋙ sequentialLimOneFunctor

@[simp]
theorem obstructionFunctor_obj (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    (obstructionFunctor (C := C) p n).obj F = obstruction F p n := rfl

@[simp]
theorem obstructionFunctor_map (τ : F ⟶ G) (p n : ℤ) :
    (obstructionFunctor (C := C) p n).map τ = obstructionMap τ p n := rfl

end CochainComplex.DecreasingDiagram
