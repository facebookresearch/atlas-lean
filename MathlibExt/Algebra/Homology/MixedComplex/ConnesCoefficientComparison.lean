/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.HomologyFunctorTransport
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesTail
public import MathlibExt.Algebra.Homology.TotalComplexMap

/-!
# Additive coefficient comparison for Connes total complexes

The existing mapped-column bicomplex isomorphism and native finite-total
comparison identify the actual Connes total of the mapped mixed complex
with the mapped original total. Supported summands retain their original
mixed degrees. Only additivity and actual finite coproducts are used.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex HomologicalComplex₂

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D] (F : C ⥤ D) [F.Additive]

private def connesBicomplexCoefficientIso (M : MixedComplex C) :
    HomologicalComplex₂.mapBicomplex F M.connesBicomplex ≅
      (F.mapMixedComplexObj M).connesBicomplex :=
  ChainComplex.mixedBicomplexFunctorIso F M.underlying M.boundaryHomotopy
    (fun n => by simpa only [boundaryHomotopy_hom] using M.B_sq n)
    (F.mapMixedComplexObj M).boundaryHomotopy
    (fun n => by simp only [boundaryHomotopy_hom, Functor.mapMixedComplexObj_B])

@[simp]
private theorem connesBicomplexCoefficientIso_hom_f (M : MixedComplex C) (p : ℕ) :
    (connesBicomplexCoefficientIso F M).hom.f p =
      (ChainComplex.mixedColumnFunctorIso F M.underlying p).hom := by
  simp only [connesBicomplexCoefficientIso, ChainComplex.mixedBicomplexFunctorIso_hom_f]

private theorem connesBicomplexCoefficientIso_naturality
    {M N : MixedComplex C} (f : M ⟶ N) :
    (HomologicalComplex₂.mapBicomplexFunctor F).map (M.connesBicomplexMap f) ≫
        (connesBicomplexCoefficientIso F N).hom =
      (connesBicomplexCoefficientIso F M).hom ≫
        (F.mapMixedComplexObj M).connesBicomplexMap (F.mapMixedComplexMap f) := by
  apply HomologicalComplex.hom_ext
  intro p
  simp only [HomologicalComplex.comp_f, connesBicomplexCoefficientIso_hom_f,
    connesBicomplexMap_f]
  exact ChainComplex.mixedColumnFunctorIso_hom_naturality F f.underlying p

/-- Mapping the original total and totalizing the mapped mixed complex
agree through the original column and finite-coproduct comparisons. -/
def connesMapTotalIso (M : MixedComplex C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.connesTotal ≅
      (F.mapMixedComplexObj M).connesTotal :=
  HomologicalComplex₂.mapTotalIso F (ComplexShape.down ℕ) M.connesBicomplex ≪≫
    HomologicalComplex₂.total.mapIso (connesBicomplexCoefficientIso F M) (ComplexShape.down ℕ)

/-- Every supported mapped summand keeps its original mixed-degree coordinate. -/
@[reassoc]
theorem map_connesSummandι_connesMapTotalIso_hom (M : MixedComplex C)
    (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j) :
    F.map (M.connesSummandι p n q j hn hj) ≫ (connesMapTotalIso F M).hom.f j =
      (F.mapMixedComplexObj M).connesSummandι p n q j hn hj := by
  simp only [connesSummandι, connesMapTotalIso, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex₂.mapTotalIso_hom_f, HomologicalComplex₂.total.mapIso_hom,
    F.map_comp, Category.assoc]
  rw [HomologicalComplex₂.map_ιTotal_comp_mapTotalXIso_hom_assoc,
    HomologicalComplex₂.ιTotal_map, connesBicomplexCoefficientIso_hom_f,
    ChainComplex.mixedColumnFunctorIso_hom_f,
    ChainComplex.mixedColumnFunctorObjIso_hom_eq F M.underlying p n q hn]
  rw [← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]

/-- The inverse total comparison restores the actual mapped original summand. -/
@[reassoc]
theorem connesSummandι_connesMapTotalIso_inv (M : MixedComplex C)
    (p n q j : ℕ) (hn : n + p = q) (hj : p + q = j) :
    (F.mapMixedComplexObj M).connesSummandι p n q j hn hj ≫
        (connesMapTotalIso F M).inv.f j = F.map (M.connesSummandι p n q j hn hj) := by
  have hi : (connesMapTotalIso F M).hom.f j ≫ (connesMapTotalIso F M).inv.f j = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f => f.f j) (connesMapTotalIso F M).hom_inv_id
  rw [← map_connesSummandι_connesMapTotalIso_hom F M p n q j hn hj, Category.assoc,
    hi, Category.comp_id]

/-- The actual Connes total comparison is natural for original mixed maps. -/
@[reassoc]
theorem connesMapTotalIso_hom_naturality {M N : MixedComplex C} (f : M ⟶ N) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (HomologicalComplex₂.total.map (M.connesBicomplexMap f) (ComplexShape.down ℕ)) ≫
        (connesMapTotalIso F N).hom =
      (connesMapTotalIso F M).hom ≫ HomologicalComplex₂.total.map
        ((F.mapMixedComplexObj M).connesBicomplexMap (F.mapMixedComplexMap f))
        (ComplexShape.down ℕ) := by
  simp only [connesMapTotalIso, Iso.trans_hom, HomologicalComplex₂.total.mapIso_hom]
  rw [← Category.assoc, HomologicalComplex₂.mapTotalIso_hom_naturality, Category.assoc,
    ← HomologicalComplex₂.total.map_comp, connesBicomplexCoefficientIso_naturality,
    HomologicalComplex₂.total.map_comp]
  simp only [Category.assoc]

/-- The inverse total comparison retains the inverse naturality square on actual totals. -/
@[reassoc]
theorem connesMapTotalIso_inv_naturality {M N : MixedComplex C} (f : M ⟶ N) :
    HomologicalComplex₂.total.map
        ((F.mapMixedComplexObj M).connesBicomplexMap (F.mapMixedComplexMap f))
        (ComplexShape.down ℕ) ≫ (connesMapTotalIso F N).inv =
      (connesMapTotalIso F M).inv ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (HomologicalComplex₂.total.map (M.connesBicomplexMap f) (ComplexShape.down ℕ)) := by
  apply (cancel_epi (connesMapTotalIso F M).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← connesMapTotalIso_hom_naturality_assoc, (connesMapTotalIso F N).hom_inv_id,
    Category.comp_id]

section OrdinaryInclusion

variable [Abelian C] [Abelian D]

/-- The original column-zero inclusion commutes with coefficient change at
the chain level, before any homology-preservation premise. -/
@[reassoc]
theorem map_connesOrdinaryInclusion (M : MixedComplex C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map M.connesOrdinaryInclusion ≫
        (connesMapTotalIso F M).hom =
      (F.mapMixedComplexObj M).connesOrdinaryInclusion := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    connesOrdinaryInclusion_f]
  exact map_connesSummandι_connesMapTotalIso_hom F M 0 n n n rfl (Nat.zero_add n)

/-- The inverse total comparison carries the mapped first-column inclusion
back to the literal mapped original inclusion. -/
@[reassoc]
theorem connesOrdinaryInclusion_connesMapTotalIso_inv (M : MixedComplex C) :
    (F.mapMixedComplexObj M).connesOrdinaryInclusion ≫ (connesMapTotalIso F M).inv =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map M.connesOrdinaryInclusion := by
  rw [← map_connesOrdinaryInclusion F M, Category.assoc,
    (connesMapTotalIso F M).hom_inv_id, Category.comp_id]

end OrdinaryInclusion

end MixedComplex
