/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneSuccessorTransition

/-!
# The actual adjacent map into the successor near-cycle tower

The original next-offset kernel map `A_r^(p+1,n) → A_(r+1)^(p,n)` is natural
in the offset and in actual coefficient maps. Following it by the original
inverse-tower transition gives the existing same-offset filtration map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The original adjacent next-offset maps form a map into the successor tower. -/
def towerAdjacentMap (p n : ℤ) :
    tower F (p + 1) n ⟶ sequentialSuccessorTower (tower F p n) where
  app i := adjacentStep F p i.unop n
  naturality i j f := by
    apply (cancel_mono (ι F p (j.unop + 1) n)).1
    change (map F (p + 1) (p + 1) j.unop i.unop le_rfl
        (by have h := leOfHom f.unop; omega) n ≫
        adjacentStep F p j.unop n) ≫ ι F p (j.unop + 1) n =
      (adjacentStep F p i.unop n ≫
        map F p p (j.unop + 1) (i.unop + 1) le_rfl
          (by have h := leOfHom f.unop; omega) n) ≫ ι F p (j.unop + 1) n
    simp only [Category.assoc, adjacentStep_ι, adjacentStep_ι_assoc, map_ι, map_ι_assoc,
      inclusion_self, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

@[simp]
theorem towerAdjacentMap_app (p n : ℤ) (r : ℕ) :
    (towerAdjacentMap F p n).app (op r) = adjacentStep F p r n := rfl

/-- The original transition recovers the existing same-offset filtration map. -/
theorem towerAdjacentMap_transition (p n : ℤ) :
    towerAdjacentMap F p n ≫ sequentialSuccessorTransition (tower F p n) =
      towerMap F p (p + 1) (by omega) n := by
  ext i
  exact adjacentStep_transition F p i.unop n

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The stronger adjacent map is natural in the original coefficient diagram. -/
theorem towerAdjacentMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    towerCoefficientMap τ (p + 1) n ≫ towerAdjacentMap G p n =
      towerAdjacentMap F p n ≫ sequentialSuccessorMap (towerCoefficientMap τ p n) := by
  ext i
  apply (cancel_mono (ι G p (i.unop + 1) n)).1
  change (coefficientMap τ (p + 1) i.unop n ≫
      adjacentStep G p i.unop n) ≫ ι G p (i.unop + 1) n =
    (adjacentStep F p i.unop n ≫ coefficientMap τ p (i.unop + 1) n) ≫
      ι G p (i.unop + 1) n
  simp only [Category.assoc, adjacentStep_ι, adjacentStep_ι_assoc,
    coefficientMap_ι, coefficientMap_ι_assoc]
  simpa only [inclusion, HomologicalComplex.comp_f, Category.assoc] using
    (congrArg (fun a : F.obj (op (p + 1)) ⟶ G.obj (op p) =>
      ι F (p + 1) i.unop n ≫ a.f n)
      (τ.naturality ((homOfLE (show p ≤ p + 1 by omega)).op))).symm

end CochainComplex.DecreasingDiagram
