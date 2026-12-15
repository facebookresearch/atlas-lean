/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleExactFunctorComparison

/-!
# Exact target transport of the original adjacent cycle and homology reader

The native short-complex homology comparison is applied to the actual adjacent
cochain quotient. Its original cycle inclusion and homology projection give
the characteristic equations before and after the finite quotient comparison.
The original near-cycle projection therefore commutes with exact target
transport at every positive offset. No product preservation is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.DecreasingDiagram

universe uC vC uD vD

namespace CochainComplex.DecreasingDiagram.ExactTarget

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The native exact-functor homology comparison preserves the cycle-class map. -/
private theorem native_homologyπ_comparison (S : ShortComplex C) :
    H.map S.homologyπ ≫ (S.mapHomologyIso H).inv =
      (S.mapCyclesIso H).inv ≫ (S.map H).homologyπ := by
  let h := S.leftHomologyData
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq h H,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq h H]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
  calc
    _ = (H.map S.homologyπ ≫ H.map h.homologyIso.hom) ≫ (h.map H).homologyIso.inv :=
      (Category.assoc _ _ _).symm
    _ = H.map (S.homologyπ ≫ h.homologyIso.hom) ≫ (h.map H).homologyIso.inv := by
      rw [← H.map_comp]
    _ = H.map (h.cyclesIso.hom ≫ h.π) ≫ (h.map H).homologyIso.inv := by
      rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    _ = (H.map h.cyclesIso.hom ≫ H.map h.π) ≫ (h.map H).homologyIso.inv := by
      rw [H.map_comp]
    _ = H.map h.cyclesIso.hom ≫ (H.map h.π ≫ (h.map H).homologyIso.inv) :=
      Category.assoc _ _ _
    _ = H.map h.cyclesIso.hom ≫ ((h.map H).cyclesIso.inv ≫ (S.map H).homologyπ) := by
      rw [← ShortComplex.LeftHomologyData.map_π,
        ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
    _ = (H.map h.cyclesIso.hom ≫ (h.map H).cyclesIso.inv) ≫ (S.map H).homologyπ :=
      (Category.assoc _ _ _).symm

variable (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The native cycle comparison is followed by the actual cochain quotient isomorphism. -/
def adjacentCyclesMap (p n : ℤ) :
    H.obj ((QuotientModel.complex F p 1).cycles n) ⟶
      (QuotientModel.complex (mappedDiagram H F) p 1).cycles n :=
  (((QuotientModel.complex F p 1).sc n).mapCyclesIso H).inv ≫
    HomologicalComplex.cyclesMap (quotientComplexIso H F p 1).hom n

/-- The native exact-functor homology map retains the original adjacent quotient. -/
def adjacentHomologyMap (p n : ℤ) :
    H.obj ((QuotientModel.complex F p 1).homology n) ⟶
      (QuotientModel.complex (mappedDiagram H F) p 1).homology n :=
  (((QuotientModel.complex F p 1).sc n).mapHomologyIso H).inv ≫
    HomologicalComplex.homologyMap (quotientComplexIso H F p 1).hom n

/-- The cycle comparison retains the native cycle inclusion and the original finite chart. -/
@[reassoc]
theorem adjacentCyclesMap_iCycles (p n : ℤ) :
    adjacentCyclesMap H F p n ≫ (QuotientModel.complex (mappedDiagram H F) p 1).iCycles n =
      H.map ((QuotientModel.complex F p 1).iCycles n) ≫ (quotientComplexIso H F p 1).hom.f n := by
  let e := ((QuotientModel.complex F p 1).sc n).mapCyclesIso H
  have hi : e.inv ≫ ((H.mapHomologicalComplex (.up ℤ)).obj
      (QuotientModel.complex F p 1)).iCycles n =
      H.map ((QuotientModel.complex F p 1).iCycles n) := by
    have h := ShortComplex.mapCyclesIso_hom_iCycles
      ((QuotientModel.complex F p 1).sc n) H
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
      (congrArg (fun f => e.inv ≫ f) h).symm
  change (e.inv ≫ HomologicalComplex.cyclesMap (quotientComplexIso H F p 1).hom n) ≫ _ = _
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, hi]

/-- The original cycle-class projection commutes with the exact target homology map. -/
@[reassoc]
theorem adjacentHomologyMap_homologyπ (p n : ℤ) :
    H.map ((QuotientModel.complex F p 1).homologyπ n) ≫ adjacentHomologyMap H F p n =
      adjacentCyclesMap H F p n ≫
        (QuotientModel.complex (mappedDiagram H F) p 1).homologyπ n := by
  change H.map ((QuotientModel.complex F p 1).sc n).homologyπ ≫
      (((QuotientModel.complex F p 1).sc n).mapHomologyIso H).inv ≫
        HomologicalComplex.homologyMap (quotientComplexIso H F p 1).hom n = _
  rw [← Category.assoc, native_homologyπ_comparison, Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  rfl

/-- Every positive-offset original cycle projection commutes before taking its class. -/
@[reassoc]
theorem cyclesMap_comparison (p n : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    H.map (AdjacentProjection.cyclesMap F p r n hr) ≫ adjacentCyclesMap H F p n =
      nearCycleMap H F p r n ≫ AdjacentProjection.cyclesMap (mappedDiagram H F) p r n hr := by
  apply (cancel_mono ((QuotientModel.complex (mappedDiagram H F) p 1).iCycles n)).1
  simp only [Category.assoc, adjacentCyclesMap_iCycles, adjacentCyclesMap_iCycles_assoc,
    AdjacentProjection.cyclesMap_i, AdjacentProjection.cyclesMap_i_assoc]
  rw [← H.map_comp, AdjacentProjection.cyclesMap_i, H.map_comp]
  have hp := congrArg (fun f => f.f n) (quotientComplexIso_π H F p 1)
  simp only [Category.assoc]
  change H.map (ι F p r n) ≫
      (H.map ((QuotientModel.projection F p 1).f n) ≫ (quotientComplexIso H F p 1).hom.f n) = _
  rw [hp, ← nearCycleMap_ι H F p r n, Category.assoc]

/-- The original positive-offset near-cycle homology reader retains the exact target map. -/
@[reassoc]
theorem homologyProjection_comparison (p n : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    H.map (AdjacentProjection.homologyProjection F p r n hr) ≫ adjacentHomologyMap H F p n =
      nearCycleMap H F p r n ≫
        AdjacentProjection.homologyProjection (mappedDiagram H F) p r n hr := by
  simp only [AdjacentProjection.homologyProjection, H.map_comp, Category.assoc]
  rw [adjacentHomologyMap_homologyπ, ← Category.assoc, cyclesMap_comparison, Category.assoc]

/-- The actual positive-offset tower reader commutes with exact target transport. -/
@[reassoc]
theorem homologyTowerMap_comparison (p n : ℤ) :
    Functor.whiskerRight (AdjacentQuotient.homologyTowerMap F p n) H ≫
        (Functor.const ℕᵒᵖ).map (adjacentHomologyMap H F p n) =
      successorTowerMap H F p n ≫ AdjacentQuotient.homologyTowerMap (mappedDiagram H F) p n := by
  apply NatTrans.ext
  funext r
  exact homologyProjection_comparison H F p n (r.unop + 1) (by omega)

instance adjacentCyclesMap_isIso (p n : ℤ) : IsIso (adjacentCyclesMap H F p n) := by
  dsimp only [adjacentCyclesMap]
  infer_instance

instance adjacentHomologyMap_isIso (p n : ℤ) : IsIso (adjacentHomologyMap H F p n) := by
  dsimp only [adjacentHomologyMap]
  infer_instance

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- Exact cycle transport preserves arbitrary original diagram coefficients. -/
@[reassoc]
theorem adjacentCyclesMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    H.map (HomologicalComplex.cyclesMap (AdjacentQuotient.quotientComplexMap τ p 1) n) ≫
        adjacentCyclesMap H G p n =
      adjacentCyclesMap H F p n ≫ HomologicalComplex.cyclesMap
        (AdjacentQuotient.quotientComplexMap (mappedCoefficient H τ) p 1) n := by
  let eF := ((QuotientModel.complex F p 1).sc n).mapCyclesIso H
  let eG := ((QuotientModel.complex G p 1).sc n).mapCyclesIso H
  have hn : H.map (HomologicalComplex.cyclesMap
      (AdjacentQuotient.quotientComplexMap τ p 1) n) ≫ eG.inv =
      eF.inv ≫ HomologicalComplex.cyclesMap ((H.mapHomologicalComplex (.up ℤ)).map
        (AdjacentQuotient.quotientComplexMap τ p 1)) n :=
    ShortComplex.mapCyclesIso_inv_naturality
      ((shortComplexFunctor C (.up ℤ) n).map (AdjacentQuotient.quotientComplexMap τ p 1)) H
  change H.map (HomologicalComplex.cyclesMap
      (AdjacentQuotient.quotientComplexMap τ p 1) n) ≫
      (eG.inv ≫ HomologicalComplex.cyclesMap (quotientComplexIso H G p 1).hom n) = _
  rw [← Category.assoc, hn, Category.assoc, ← HomologicalComplex.cyclesMap_comp,
    quotientComplexIso_coefficient, HomologicalComplex.cyclesMap_comp, ← Category.assoc]
  rfl

/-- Exact homology transport preserves the same noninvertible original coefficients. -/
@[reassoc]
theorem adjacentHomologyMap_coefficient (τ : F ⟶ G) (p n : ℤ) :
    H.map (HomologicalComplex.homologyMap (AdjacentQuotient.quotientComplexMap τ p 1) n) ≫
        adjacentHomologyMap H G p n =
      adjacentHomologyMap H F p n ≫ HomologicalComplex.homologyMap
        (AdjacentQuotient.quotientComplexMap (mappedCoefficient H τ) p 1) n := by
  let eF := ((QuotientModel.complex F p 1).sc n).mapHomologyIso H
  let eG := ((QuotientModel.complex G p 1).sc n).mapHomologyIso H
  have hn : H.map (HomologicalComplex.homologyMap
      (AdjacentQuotient.quotientComplexMap τ p 1) n) ≫ eG.inv =
      eF.inv ≫ HomologicalComplex.homologyMap ((H.mapHomologicalComplex (.up ℤ)).map
        (AdjacentQuotient.quotientComplexMap τ p 1)) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor C (.up ℤ) n).map (AdjacentQuotient.quotientComplexMap τ p 1)) H
  change H.map (HomologicalComplex.homologyMap
      (AdjacentQuotient.quotientComplexMap τ p 1) n) ≫
      (eG.inv ≫ HomologicalComplex.homologyMap (quotientComplexIso H G p 1).hom n) = _
  rw [← Category.assoc, hn, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    quotientComplexIso_coefficient, HomologicalComplex.homologyMap_comp, ← Category.assoc]
  rfl

end CochainComplex.DecreasingDiagram.ExactTarget
