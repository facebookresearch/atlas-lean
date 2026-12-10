/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Functor transport of the actual mixed homology operator

An additive functor maps the original boundary homotopy. When it preserves
homology, the native cycle and homology comparison isomorphisms intertwine
the original degree-one B operators. No replacement homology objects or
assumed operator equations are used.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category HomologicalComplex

namespace CategoryTheory.ShortComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (S : ShortComplex C) (F : C ⥤ D) [F.Additive]
  [S.HasHomology] [(S.map F).HasHomology] [F.PreservesLeftHomologyOf S]

/-- The native homology comparison sends actual cycle classes through
the native cycle comparison and the mapped original class projection. -/
@[reassoc]
theorem homologyπ_mapHomologyIso_hom :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [S.leftHomologyData.mapHomologyIso_eq F,
    S.leftHomologyData.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    LeftHomologyData.map_π, ← F.map_comp,
    LeftHomologyData.π_comp_homologyIso_inv, F.map_comp]

end CategoryTheory.ShortComplex

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The mapped original zero homotopy, with its native endpoints identified
with zero. The relevant hom family remains F.map of the original family. -/
def mapBoundaryHomotopy (M : MixedComplex C) :
    Homotopy (0 : (F.mapMixedComplexObj M).underlying ⟶
      (F.mapMixedComplexObj M).underlying) 0 :=
  (Homotopy.ofEq ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map_zero
    (X := M.underlying) (Y := M.underlying)).symm).trans
    ((F.mapHomotopy M.boundaryHomotopy).trans
      (Homotopy.ofEq ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map_zero
        (X := M.underlying) (Y := M.underlying))))

/-- Normalizing the native zero endpoints adds only zero homotopy components. -/
@[simp]
theorem mapBoundaryHomotopy_hom (M : MixedComplex C) (i j : ℕ) :
    (mapBoundaryHomotopy F M).hom i j = F.map (M.boundaryHomotopy.hom i j) := by
  simp [mapBoundaryHomotopy, Homotopy.trans, Homotopy.ofEq, Functor.mapHomotopy]

/-- The mapped native family is exactly the existing mixed boundary homotopy,
including every off-shape component. -/
theorem boundaryHomotopy_mapMixedComplexObj (M : MixedComplex C) :
    (F.mapMixedComplexObj M).boundaryHomotopy = mapBoundaryHomotopy F M := by
  apply Homotopy.ext
  funext i j
  by_cases hij : (ComplexShape.down ℕ).Rel j i
  · have hj : j = i + 1 := by change i + 1 = j at hij; omega
    subst j
    simp only [boundaryHomotopy_hom, mapBoundaryHomotopy_hom,
      Functor.mapMixedComplexObj_B]
  · rw [(F.mapMixedComplexObj M).boundaryHomotopy.zero i j hij,
      (mapBoundaryHomotopy F M).zero i j hij]

section PreservesHomology

variable [F.PreservesHomology] (M : MixedComplex C) (n : ℕ)
  [M.underlying.HasHomology n] [M.underlying.HasHomology (n + 1)]
  [(F.mapMixedComplexObj M).underlying.HasHomology n]
  [(F.mapMixedComplexObj M).underlying.HasHomology (n + 1)]

/-- The inverse native cycle comparison preserves the original cycle inclusion.
This follows from the forward native comparison, without an extra exactness
or injectivity assumption on the functor. -/
@[reassoc]
theorem mapCyclesIso_inv_iCycles :
    ((M.underlying.sc n).mapCyclesIso F).inv ≫
        (F.mapMixedComplexObj M).underlying.iCycles n =
      F.map (M.underlying.iCycles n) := by
  apply (cancel_epi ((M.underlying.sc n).mapCyclesIso F).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
    ((M.underlying.sc n).mapCyclesIso_hom_iCycles F).symm

/-- The native cycle comparison intertwines the actual mixed B operators. -/
@[reassoc]
theorem mapCyclesIso_hom_cyclesB :
    (F.mapMixedComplexObj M).cyclesB n ≫
        ((M.underlying.sc (n + 1)).mapCyclesIso F).hom =
      ((M.underlying.sc n).mapCyclesIso F).hom ≫ F.map (M.cyclesB n) := by
  apply (cancel_mono ((M.underlying.sc (n + 1)).mapCyclesIso F).inv).1
  apply (cancel_mono (F.mapMixedComplexObj M).underlying.iCycles (n + 1)).1
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc, cyclesB_iCycles, mapCyclesIso_inv_iCycles,
    ← F.map_comp, cyclesB_iCycles, F.map_comp,
    ShortComplex.mapCyclesIso_hom_iCycles_assoc]

/-- The cycle-class square is the native quotient square, on the original
homology of the mapped chain complex. -/
@[reassoc]
theorem homologyπ_mapMixedComplexObj :
    (F.mapMixedComplexObj M).underlying.homologyπ n ≫
        ((M.underlying.sc n).mapHomologyIso F).hom =
      ((M.underlying.sc n).mapCyclesIso F).hom ≫
        F.map (M.underlying.homologyπ n) :=
  (M.underlying.sc n).homologyπ_mapHomologyIso_hom F

/-- The native homology comparison intertwines B on actual homology classes.
The proof uses the earned cycle square and the original class projections. -/
@[reassoc]
theorem mapHomologyIso_hom_homologyB :
    (F.mapMixedComplexObj M).homologyB n ≫
        ((M.underlying.sc (n + 1)).mapHomologyIso F).hom =
      ((M.underlying.sc n).mapHomologyIso F).hom ≫ F.map (M.homologyB n) := by
  apply (cancel_epi (F.mapMixedComplexObj M).underlying.homologyπ n).1
  simp only [Category.assoc]
  rw [homologyπ_homologyB_assoc, homologyπ_mapMixedComplexObj,
    homologyπ_mapMixedComplexObj_assoc, ← F.map_comp, homologyπ_homologyB,
    F.map_comp, ← mapCyclesIso_hom_cyclesB_assoc]

/-- The inverse homology comparison obeys the inverse B square because
the already-constructed native comparison is invertible. -/
@[reassoc]
theorem mapHomologyIso_inv_homologyB :
    F.map (M.homologyB n) ≫
        ((M.underlying.sc (n + 1)).mapHomologyIso F).inv =
      ((M.underlying.sc n).mapHomologyIso F).inv ≫
        (F.mapMixedComplexObj M).homologyB n := by
  apply (cancel_epi ((M.underlying.sc n).mapHomologyIso F).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← mapHomologyIso_hom_homologyB_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original B-square remains zero after applying the functor to the
actual homology objects; it is not an assumed transport equation. -/
theorem map_homologyB_comp [M.underlying.HasHomology (n + 2)] :
    F.map (M.homologyB n) ≫ F.map (M.homologyB (n + 1)) = 0 := by
  rw [← F.map_comp, homologyB_comp, F.map_zero]

end PreservesHomology

end MixedComplex
