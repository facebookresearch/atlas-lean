/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleTower

/-!
# Natural maps of decreasing near-cycle towers

A natural transformation of the original decreasing cochain diagrams gives
actual maps of their quotient tests and near-cycle kernels. These maps commute
with both the inverse-tower transitions and filtration inclusions. All maps
are characterized by the original kernel and cokernel projections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  {F G H : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- The quotient map induced by the original coefficient transformation. -/
def coefficientQuotientMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    quotient F p r n ⟶ quotient G p r n :=
  cokernel.map ((inclusion F p (p + (r : ℤ)) (by omega)).f n)
    ((inclusion G p (p + (r : ℤ)) (by omega)).f n)
    ((τ.app (op (p + (r : ℤ)))).f n) ((τ.app (op p)).f n) (by
      simpa only [inclusion, HomologicalComplex.comp_f] using
        congrArg (fun a : F.obj (op (p + (r : ℤ))) ⟶ G.obj (op p) => a.f n)
          (τ.naturality ((homOfLE (show p ≤ p + (r : ℤ) by omega)).op)))

@[reassoc (attr := simp)]
theorem coefficientQuotientMap_π (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f n) ≫
      coefficientQuotientMap τ p r n =
        (τ.app (op p)).f n ≫
          cokernel.π ((inclusion G p (p + (r : ℤ)) (by omega)).f n) := by
  simp only [coefficientQuotientMap, cokernel.map, cokernel.π_desc]

/-- The original cochain component restricts to the native near-cycle kernel. -/
def coefficientMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F p r n ⟶ nearCycles G p r n :=
  kernel.map (nearCycleTest F p r n) (nearCycleTest G p r n)
    ((τ.app (op p)).f n) (coefficientQuotientMap τ p r (n + 1)) (by
      calc
        nearCycleTest F p r n ≫ coefficientQuotientMap τ p r (n + 1) =
            (F.obj (op p)).d n (n + 1) ≫
              ((τ.app (op p)).f (n + 1) ≫
                cokernel.π ((inclusion G p (p + (r : ℤ))
              (le_add_of_nonneg_right (Int.natCast_nonneg r))).f (n + 1))) := by
          simp only [nearCycleTest, Category.assoc, coefficientQuotientMap_π]
        _ = ((F.obj (op p)).d n (n + 1) ≫ (τ.app (op p)).f (n + 1)) ≫
            cokernel.π ((inclusion G p (p + (r : ℤ))
              (le_add_of_nonneg_right (Int.natCast_nonneg r))).f (n + 1)) :=
          (Category.assoc _ _ _).symm
        _ = ((τ.app (op p)).f n ≫ (G.obj (op p)).d n (n + 1)) ≫
            cokernel.π ((inclusion G p (p + (r : ℤ))
              (le_add_of_nonneg_right (Int.natCast_nonneg r))).f (n + 1)) := by
          rw [← (τ.app (op p)).comm n (n + 1)]
        _ = (τ.app (op p)).f n ≫ nearCycleTest G p r n := by
          simp only [nearCycleTest, Category.assoc])

@[reassoc (attr := simp)]
theorem coefficientMap_ι (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap τ p r n ≫ ι G p r n = ι F p r n ≫ (τ.app (op p)).f n := by
  simp only [coefficientMap, kernel.map, kernel.lift_ι]

@[simp]
theorem coefficientMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap (𝟙 F) p r n = 𝟙 _ := by
  apply (cancel_mono (ι F p r n)).1
  simp only [coefficientMap_ι, NatTrans.id_app, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

@[reassoc]
theorem coefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p : ℤ) (r : ℕ) (n : ℤ) :
    coefficientMap (τ ≫ σ) p r n =
      coefficientMap τ p r n ≫ coefficientMap σ p r n := by
  apply (cancel_mono (ι H p r n)).1
  simp only [Category.assoc, coefficientMap_ι_assoc, coefficientMap_ι,
    NatTrans.comp_app, HomologicalComplex.comp_f]

/-- An actual coefficient transformation induces a map of inverse towers. -/
def towerCoefficientMap (τ : F ⟶ G) (p n : ℤ) : tower F p n ⟶ tower G p n where
  app i := coefficientMap τ p i.unop n
  naturality i j f := by
    apply (cancel_mono (ι G p j.unop n)).1
    change (map F p p j.unop i.unop le_rfl (by have h := leOfHom f.unop; omega) n ≫
        coefficientMap τ p j.unop n) ≫ ι G p j.unop n =
      (coefficientMap τ p i.unop n ≫
        map G p p j.unop i.unop le_rfl (by have h := leOfHom f.unop; omega) n) ≫
          ι G p j.unop n
    simp only [Category.assoc, map_ι_assoc, map_ι, coefficientMap_ι_assoc,
      coefficientMap_ι, inclusion_self, HomologicalComplex.id_f,
      Category.id_comp, Category.comp_id]

@[simp]
theorem towerCoefficientMap_id (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ) :
    towerCoefficientMap (𝟙 F) p n = 𝟙 _ := by
  ext i
  exact coefficientMap_id F p i.unop n

@[reassoc]
theorem towerCoefficientMap_comp (τ : F ⟶ G) (σ : G ⟶ H) (p n : ℤ) :
    towerCoefficientMap (τ ≫ σ) p n =
      towerCoefficientMap τ p n ≫ towerCoefficientMap σ p n := by
  ext i
  exact coefficientMap_comp τ σ p i.unop n

/-- Filtration inclusion is natural in the actual coefficient diagram. -/
theorem towerMap_coefficient (τ : F ⟶ G) (p q : ℤ) (hpq : p ≤ q) (n : ℤ) :
    towerMap F p q hpq n ≫ towerCoefficientMap τ p n =
      towerCoefficientMap τ q n ≫ towerMap G p q hpq n := by
  ext i
  apply (cancel_mono (ι G p i.unop n)).1
  change (map F p q i.unop i.unop hpq (by omega) n ≫
      coefficientMap τ p i.unop n) ≫ ι G p i.unop n =
    (coefficientMap τ q i.unop n ≫
      map G p q i.unop i.unop hpq (by omega) n) ≫ ι G p i.unop n
  simp only [Category.assoc, map_ι_assoc, map_ι,
    coefficientMap_ι_assoc, coefficientMap_ι]
  simpa only [inclusion, HomologicalComplex.comp_f, Category.assoc] using
    congrArg (fun a : F.obj (op q) ⟶ G.obj (op p) => ι F q i.unop n ≫ a.f n)
      (τ.naturality ((homOfLE hpq).op))

/-- Taking the near-cycle tower at one position is a functor of the original
decreasing cochain diagram. -/
def towerFunctor (p n : ℤ) : (ℤᵒᵖ ⥤ CochainComplex C ℤ) ⥤ (ℕᵒᵖ ⥤ C) where
  obj F := tower F p n
  map τ := towerCoefficientMap τ p n
  map_id F := towerCoefficientMap_id F p n
  map_comp τ σ := towerCoefficientMap_comp τ σ p n

end CochainComplex.DecreasingDiagram
