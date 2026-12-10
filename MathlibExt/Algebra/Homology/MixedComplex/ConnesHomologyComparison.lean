/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFiniteFunctor
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesCoefficientComparison

/-!
# Native homology comparison for coefficient change in Connes complexes

Additivity gives the chain comparison. Preservation of native homology
then compares actual Connes cycle and homology objects with the mapped
original objects. Original cycle inclusions and class projections characterize
the comparison. The column-zero homology map retains the original I square.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D]
  [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- Homology of the actual finite Connes total, without an abelian-category
requirement beyond the stated availability of homology. -/
def connesFiniteHomologyFunctor (n : ℕ) : MixedComplex C ⥤ C :=
  connesFiniteTotalFunctor ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n

/-- The native cycle comparison on the original Connes total, transported by
the earned total-chain isomorphism. -/
def connesMapCyclesIso (M : MixedComplex C) (n : ℕ) :
    (F.mapMixedComplexObj M).connesTotal.cycles n ≅ F.obj (M.connesTotal.cycles n) :=
  ShortComplex.cyclesMapIso
      ((HomologicalComplex.shortComplexFunctor D (ComplexShape.down ℕ) n).mapIso
        (connesMapTotalIso F M).symm) ≪≫
    (M.connesTotal.sc n).mapCyclesIso F

/-- The actual homology comparison uses the original native class objects. -/
def connesMapHomologyIso (M : MixedComplex C) (n : ℕ) :
    (F.mapMixedComplexObj M).connesTotal.homology n ≅ F.obj (M.connesTotal.homology n) :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).mapIso
      (connesMapTotalIso F M).symm ≪≫
    (M.connesTotal.sc n).mapHomologyIso F

@[simp] theorem connesMapCyclesIso_hom (M : MixedComplex C) (n : ℕ) :
    (connesMapCyclesIso F M n).hom =
      HomologicalComplex.cyclesMap (connesMapTotalIso F M).inv n ≫
        ((M.connesTotal.sc n).mapCyclesIso F).hom := rfl

@[simp] theorem connesMapHomologyIso_hom (M : MixedComplex C) (n : ℕ) :
    (connesMapHomologyIso F M n).hom =
      HomologicalComplex.homologyMap (connesMapTotalIso F M).inv n ≫
        ((M.connesTotal.sc n).mapHomologyIso F).hom := rfl

/-- Actual cycle inclusions are preserved through the original total comparison. -/
@[reassoc]
theorem connesMapCyclesIso_hom_iCycles (M : MixedComplex C) (n : ℕ) :
    (connesMapCyclesIso F M n).hom ≫ F.map (M.connesTotal.iCycles n) =
      (F.mapMixedComplexObj M).connesTotal.iCycles n ≫ (connesMapTotalIso F M).inv.f n := by
  rw [connesMapCyclesIso_hom, Category.assoc,
    ShortComplex.mapCyclesIso_hom_iCycles, HomologicalComplex.cyclesMap_i]

/-- Actual cycle classes map through the native cycle comparison and mapped
original projection; the equation is proved before any element readback. -/
@[reassoc]
theorem connes_homologyπ_mapHomologyIso (M : MixedComplex C) (n : ℕ) :
    (F.mapMixedComplexObj M).connesTotal.homologyπ n ≫ (connesMapHomologyIso F M n).hom =
      (connesMapCyclesIso F M n).hom ≫ F.map (M.connesTotal.homologyπ n) := by
  rw [connesMapHomologyIso_hom, connesMapCyclesIso_hom, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    (M.connesTotal.sc n).homologyπ_mapHomologyIso_hom F]

/-- The actual homology comparison is natural for all original mixed maps. -/
@[reassoc]
theorem connesMapHomologyIso_hom_naturality {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap
        (connesFiniteTotalFunctor.map (F.mapMixedComplexMap f)) n ≫
        (connesMapHomologyIso F N n).hom =
      (connesMapHomologyIso F M n).hom ≫
        F.map (HomologicalComplex.homologyMap (connesFiniteTotalFunctor.map f) n) := by
  rw [connesMapHomologyIso_hom, connesMapHomologyIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, connesFiniteTotalFunctor_map,
    connesMapTotalIso_inv_naturality, HomologicalComplex.homologyMap_comp, Category.assoc]
  rw [ShortComplex.mapHomologyIso_hom_naturality_assoc]

/-- The actual Connes homology comparison is a natural isomorphism of the
original finite Connes homology functors. -/
def connesMapHomologyNatIso (n : ℕ) :
    F.mapMixedComplex ⋙ connesFiniteHomologyFunctor (C := D) n ≅
      connesFiniteHomologyFunctor (C := C) n ⋙ F :=
  NatIso.ofComponents (fun M => connesMapHomologyIso F M n)
    (fun f => connesMapHomologyIso_hom_naturality F f n)

section OrdinaryInclusion

variable [Abelian C] [Abelian D]

/-- The original ordinary-homology I map commutes with the earned native
Connes homology comparison. -/
@[reassoc]
theorem connes_I_mapHomologyIso (M : MixedComplex C) (n : ℕ) :
    HomologicalComplex.homologyMap (F.mapMixedComplexObj M).connesOrdinaryInclusion n ≫
        (connesMapHomologyIso F M n).hom =
      ((M.underlying.sc n).mapHomologyIso F).hom ≫
        F.map (HomologicalComplex.homologyMap M.connesOrdinaryInclusion n) := by
  rw [connesMapHomologyIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp_assoc,
    connesOrdinaryInclusion_connesMapTotalIso_inv]
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n).map
      M.connesOrdinaryInclusion) F

end OrdinaryInclusion

end MixedComplex
