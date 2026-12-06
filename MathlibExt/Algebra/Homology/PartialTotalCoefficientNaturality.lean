/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalEIntCoefficientComparison

/-!
# Naturality in a coefficient transformation

A natural transformation between additive coefficient functors acts on
chain complexes and bicomplexes through the native mapped-complex
construction. The canonical total and finite partial-total comparisons
commute with those actual chain and bicomplex maps. The finite inverse
comparison is natural as well, with its isomorphism earned from finite
coproduct preservation. No homology-preservation or exactness hypothesis
enters these statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w₁ w₂ w₁₂

namespace HomologicalComplex₂

section Total

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (γ : Φ ⟶ Ψ)
  {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
  (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c₁₂]
  [(mapBicomplex Φ K).HasTotal c₁₂] [(mapBicomplex Ψ K).HasTotal c₁₂]

/-- The total comparison commutes with the actual native bicomplex map
induced by a coefficient transformation and its native chain-complex map. -/
@[reassoc]
theorem totalCoefficientComparison_naturality_coefficient :
    total.map (((γ.mapHomologicalComplex c₂).mapHomologicalComplex c₁).app K) c₁₂ ≫
        totalCoefficientComparison Ψ c₁₂ K =
      totalCoefficientComparison Φ c₁₂ K ≫
        (γ.mapHomologicalComplex c₁₂).app (K.total c₁₂) := by
  ext n
  change (total.map (((γ.mapHomologicalComplex c₂).mapHomologicalComplex c₁).app K)
      c₁₂).f n ≫ totalCoefficientComparisonX Ψ c₁₂ K n =
    totalCoefficientComparisonX Φ c₁₂ K n ≫ γ.app ((K.total c₁₂).X n)
  apply total.hom_ext
  intro p q h
  calc
    _ = γ.app ((K.X p).X q) ≫ Ψ.map (K.ιTotal c₁₂ p q n h) := by
      rw [ιTotal_map_assoc, ιTotal_totalCoefficientComparisonX]
      all_goals rfl
    _ = Φ.map (K.ιTotal c₁₂ p q n h) ≫ γ.app ((K.total c₁₂).X n) :=
      (γ.naturality (K.ιTotal c₁₂ p q n h)).symm
    _ = _ := by rw [← Category.assoc, ιTotal_totalCoefficientComparisonX]

end Total

section Finite

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasFiniteCoproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasFiniteCoproducts D]
  {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (γ : Φ ⟶ Ψ)

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteCoproducts

variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The finite comparison commutes with the actual native coefficient map
on the bicomplex and the native coefficient map on its partial total. -/
@[reassoc]
theorem partialTotalCoefficientComparison_naturality_coefficient (k : ℕ) :
    (mapBicomplex Φ K).partialTotalHom
        (((γ.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).app K) k ≫ partialTotalCoefficientComparison Ψ K k =
      partialTotalCoefficientComparison Φ K k ≫
        (γ.mapHomologicalComplex (ComplexShape.down ℕ)).app (K.partialTotal k) := by
  apply (mapBicomplex Φ K).partialTotal_hom_ext k
  intro i q n hn
  change (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      ((mapBicomplex Φ K).partialTotalHom
        (((γ.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).app K) k).f n ≫
      (partialTotalCoefficientComparison Ψ K k).f n =
    (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      (partialTotalCoefficientComparison Φ K k).f n ≫ γ.app ((K.partialTotal k).X n)
  calc
    _ = γ.app ((K.X i.1).X q) ≫ Ψ.map (K.partialTotalComponent k i q n hn) := by
      rw [partialTotalComponent_naturality_assoc, partialTotalCoefficientComparison_cell]
      all_goals rfl
    _ = Φ.map (K.partialTotalComponent k i q n hn) ≫
        γ.app ((K.partialTotal k).X n) :=
      (γ.naturality (K.partialTotalComponent k i q n hn)).symm
    _ = _ := by rw [← Category.assoc, partialTotalCoefficientComparison_cell]

/-- The forward finite-stage coefficient isomorphism has the same native
coefficient naturality. Its invertibility is the previously earned finite
coproduct conclusion, rather than an additional premise. -/
@[reassoc]
theorem partialTotalCoefficientIso_naturality_coefficient (k : ℕ) :
    (γ.mapHomologicalComplex (ComplexShape.down ℕ)).app (K.partialTotal k) ≫
        (partialTotalCoefficientIso Ψ K k).hom =
      (partialTotalCoefficientIso Φ K k).hom ≫
        (mapBicomplex Φ K).partialTotalHom
          (((γ.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
            (ComplexShape.down ℕ)).app K) k := by
  apply (cancel_mono (partialTotalCoefficientIso Ψ K k).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [partialTotalCoefficientIso_inv,
    partialTotalCoefficientComparison_naturality_coefficient γ K k]
  rw [← partialTotalCoefficientIso_inv, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- The genuine finite-stage inverses commute with the native coefficient
transformation on the bicomplex and on its original partial total. -/
@[reassoc]
theorem partialTotalCoefficientIso_inv_naturality_coefficient (k : ℕ) :
    (mapBicomplex Φ K).partialTotalHom
        (((γ.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).app K) k ≫ (partialTotalCoefficientIso Ψ K k).inv =
      (partialTotalCoefficientIso Φ K k).inv ≫
        (γ.mapHomologicalComplex (ComplexShape.down ℕ)).app (K.partialTotal k) := by
  rw [partialTotalCoefficientIso_inv, partialTotalCoefficientIso_inv]
  exact partialTotalCoefficientComparison_naturality_coefficient γ K k

end Finite

section DifferentialsAndBoundaries

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasFiniteCoproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasFiniteCoproducts D]
  (Φ : C ⥤ D) [Φ.Additive]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The finite-stage inverse transports the actual chain differential. -/
@[reassoc]
theorem partialTotalCoefficientIso_inv_d (k n m : ℕ) :
    (partialTotalCoefficientIso Φ K k).inv.f n ≫ Φ.map ((K.partialTotal k).d n m) =
      ((mapBicomplex Φ K).partialTotal k).d n m ≫
        (partialTotalCoefficientIso Φ K k).inv.f m :=
  (partialTotalCoefficientIso Φ K k).inv.comm n m

/-- A boundary witness in a mapped finite stage is carried by the genuine
inverse to the image of the original-stage differential. The actual
witness is retained; no exactness or homology assumption is needed. -/
@[reassoc]
theorem partialTotalCoefficientIso_inv_boundary (k p n : ℕ) {A : D}
    (w : A ⟶ ((mapBicomplex Φ K).partialTotal k).X p) :
    (w ≫ ((mapBicomplex Φ K).partialTotal k).d p n) ≫
        (partialTotalCoefficientIso Φ K k).inv.f n =
      (w ≫ (partialTotalCoefficientIso Φ K k).inv.f p) ≫
        Φ.map ((K.partialTotal k).d p n) := by
  rw [Category.assoc, ← partialTotalCoefficientIso_inv_d, ← Category.assoc]

end DifferentialsAndBoundaries

end HomologicalComplex₂
