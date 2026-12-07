/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HorizontalProjection
public import MathlibExt.Algebra.Homology.PartialTotalProjectionCycles
public import MathlibExt.Algebra.Homology.CartanEilenberg.SecondPage
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalMap
public import MathlibExt.Algebra.Homology.Functor

/-!
# Mapping the actual horizontal quotient of split rows

The native degree-zero homology quotient commutes with an additive
coefficient functor on each actual split row. The native finite-total
comparison therefore identifies the mapped horizontal chain projection
with the actual horizontal projection of the mapped bicomplex.
-/

@[expose] public noncomputable section

universe uC uD vC vD

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] (U : C ⥤ D) [U.Additive]

/-- The original degree-zero row quotient is preserved by the actual native split-row homology comparison. -/
@[reassoc]
lemma zeroHomologyProjection_map (K : ChainComplex C ℕ) (s : HomologicalComplex.Splitting K) :
    zeroHomologyProjection ((U.mapHomologicalComplex (.down ℕ)).obj K) ≫
        (s.mapHomologyIso U 0).hom = U.map (zeroHomologyProjection K) := by
  letI := s.preservesLeftHomologyOf U 0
  letI := s.preservesRightHomologyOf U 0
  letI := s.hasHomology_map U 0
  let L := (U.mapHomologicalComplex (.down ℕ)).obj K
  letI : IsIso (L.iCycles 0) := L.isIso_iCycles 0 0 rfl (by simp)
  apply (cancel_epi (L.iCycles 0)).1
  rw [iCycles_comp_zeroHomologyProjection]
  have h := ShortComplex.homologyπ_comp_mapHomologyIso_hom (K.sc 0) U
  change ((K.sc 0).map U).homologyπ ≫ ((K.sc 0).mapHomologyIso U).hom =
    L.iCycles 0 ≫ U.map (zeroHomologyProjection K)
  rw [h, ← iCycles_comp_zeroHomologyProjection K, U.map_comp]
  rw [← Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
  rfl

/-- The native mapped total and native mapped row-homology comparisons preserve the actual original horizontal
projection. -/
@[reassoc]
lemma horizontalProjection_map
    (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))
    (s : ∀ p, HomologicalComplex.Splitting (B.X p)) :
    (firstQuadrantMapTotalIso U B).hom ≫ (mapBicomplex U B).horizontalProjection ≫
        (verticalHomologyComplexMapFunctorIso B 0 s U).hom =
      (U.mapHomologicalComplex (.down ℕ)).map B.horizontalProjection := by
  let BU := mapBicomplex U B
  let e := firstQuadrantMapTotalIso U B
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_epi (e.inv.f n)).1
  simp only [HomologicalComplex.comp_f, Category.assoc]
  have hcancel : e.inv.f n ≫ e.hom.f n = 𝟙 _ :=
    HomologicalComplex.congr_hom e.inv_hom_id n
  rw [← Category.assoc, hcancel, Category.id_comp]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hι : BU.ιTotal (.down ℕ) p q n hpq ≫ e.inv.f n =
      U.map (B.ιTotal (.down ℕ) p q n hpq) := by
    exact mapped_ιTotal_comp_firstQuadrantMapTotalXIso_inv U B p q n hpq
  cases q with
  | zero =>
      obtain rfl : p = n := by omega
      rw [BU.horizontalProjection_on_zero_row_assoc, hι]
      rw [← U.map_comp, B.horizontalProjection_on_zero_row]
      change zeroHomologyProjection ((U.mapHomologicalComplex (.down ℕ)).obj (B.X n)) ≫
        ((s n).mapHomologyIso U 0).hom = U.map (zeroHomologyProjection (B.X n))
      exact zeroHomologyProjection_map U (B.X n) (s n)
  | succ q =>
      rw [BU.horizontalProjection_on_positive_row_assoc, hι]
      rw [← U.map_comp, B.horizontalProjection_on_positive_row, U.map_zero]
      exact zero_comp

end HomologicalComplex₂
