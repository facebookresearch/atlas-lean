/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageCapture
public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularUnion
public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexContainment

/-!
# Bounded selected unions of a fixed free-image history

Restrict a supplied family of subcomplexes along its actual incidence embedding. The named stage
legs and the cell count are read from the same union. A supplied factor in a retained piece
transports through the union at that stage; no compactness principle chooses a piece or a stage.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageUnionCapture

open EffectiveCellularSubcomplexContainment

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C]
  [HasColimitsOfSize.{w, w} C] {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {D A : C} {U V : Under D} {f : U ⟶ V}
  {c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f.right}
  {E I : Type w} (t : I → CellularSubcomplex c) (e : E ↪ I) (h : EffectiveCofibrations C)

/-- Form the original union only over the supplied retained incidences. -/
abbrev restrictedUnion : CellularSubcomplex c :=
  EffectiveCellularUnion.unionSubcomplex (t ∘ e) h

/-- The full union uses the same original pieces and the same ambient history. -/
abbrev fullUnion : CellularSubcomplex c := EffectiveCellularUnion.unionSubcomplex t h

omit [HasBinaryCoproducts C] in
/-- The exact original support inclusion for the restricted family. -/
theorem restrictedSupportLE : SupportLE d c (restrictedUnion t e h) (fullUnion t h) := by
  change (restrictedUnion t e h).support ⊆ (fullUnion t h).support
  rw [EffectiveCellularUnion.union_support (t ∘ e) h, EffectiveCellularUnion.union_support t h]
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨e i, hi⟩

/-- The restricted union tests the original retained occurrences in the whole relative history. -/
theorem mem_restricted (a : c.Cells) :
    imageCellsEquiv c a ∈ (selected (restrictedUnion t e h)).support ↔
      ∃ i : E, a ∈ (t (e i)).support := by
  rw [selected_mem_image, EffectiveCellularUnion.union_support (t ∘ e) h]
  exact Set.mem_iUnion

/-- At the same original stage, compare the restricted union with the full one under the root. -/
@[implicit_reducible]
def stageContainment (j : O) :
    (selected (restrictedUnion t e h)).complex.F.obj j ⟶
      (selected (fullUnion t h)).complex.F.obj j :=
  Under.homMk (stageMap d c _ _ h (restrictedSupportLE t e h) j) (by
    change (U.hom ≫ (restrictedUnion t e h).complex.rootAtStage j) ≫
        stageMap d c _ _ h (restrictedSupportLE t e h) j =
      U.hom ≫ (fullUnion t h).complex.rootAtStage j
    rw [Category.assoc]
    exact congrArg (fun k => U.hom ≫ k)
      (stageMap_root d c _ _ h (restrictedSupportLE t e h) j))

/-- The comparison reads the actual ambient comparison from the same two union stages. -/
theorem stageContainment_ambient (j : O) :
    stageContainment t e h j ≫ (selected (fullUnion t h)).comparison.app j =
      (selected (restrictedUnion t e h)).comparison.app j := by
  apply Under.UnderMorphism.ext
  exact stageMap_ambient d c _ _ h (restrictedSupportLE t e h) j

/-- On a retained incidence use the named inclusion of its very same stage into the union. -/
@[implicit_reducible]
def incidentStage (i : E) (j : O) :
    (selected (t (e i))).complex.F.obj j ⟶
      (selected (restrictedUnion t e h)).complex.F.obj j :=
  (selectedComparison (f := selectedHom (restrictedUnion t e h))
    (EffectiveCellularUnion.pieceSubcomplex (t ∘ e) h i)).app j

/-- On the full family use its own chosen stage inclusion at the original incidence. -/
@[implicit_reducible]
def fullIncidentStage (i : I) (j : O) :
    (selected (t i)).complex.F.obj j ⟶ (selected (fullUnion t h)).complex.F.obj j :=
  (selectedComparison (f := selectedHom (fullUnion t h))
    (EffectiveCellularUnion.pieceSubcomplex t h i)).app j

/-- The original ambient comparison retains the literal piece-stage leg. -/
theorem incidentStage_ambient (i : E) (j : O) :
    incidentStage t e h i j ≫ (selected (restrictedUnion t e h)).comparison.app j =
      (selected (t (e i))).comparison.app j := by
  apply Under.UnderMorphism.ext
  exact EffectiveCellularUnion.inclusion_comparison (t ∘ e) i (some j)

/-- Inclusion into the full union agrees on the very same retained piece, at the same stage. -/
theorem incidentStage_containment (i : E) (j : O) :
    incidentStage t e h i j ≫ stageContainment t e h j = fullIncidentStage t h (e i) j := by
  apply Under.UnderMorphism.ext
  let _ : Mono ((fullUnion t h).comparison.app j) := stageComparisonMono d c h _ j
  change (incidentStage t e h i j).right ≫ (stageContainment t e h j).right =
    (fullIncidentStage t h (e i) j).right
  apply (cancel_mono ((fullUnion t h).comparison.app j)).1
  change (EffectiveCellularUnion.inclusion (t ∘ e) i (some j) ≫
      stageMap d c _ _ h (restrictedSupportLE t e h) j) ≫ (fullUnion t h).comparison.app j =
    EffectiveCellularUnion.inclusion t (e i) (some j) ≫ (fullUnion t h).comparison.app j
  rw [Category.assoc, stageMap_ambient]
  exact (EffectiveCellularUnion.inclusion_comparison (t ∘ e) i (some j)).trans
    (EffectiveCellularUnion.inclusion_comparison t (e i) (some j)).symm

/-- The actual whole cell count charges each retained incidence only against its supplied budget. -/
theorem restricted_count (γ : I → Cardinal.{w})
    (hγ : ∀ i : E, Cardinal.mk (t (e i)).complex.Cells ≤ γ (e i)) :
    Cardinal.mk (selected (restrictedUnion t e h)).complex.Cells ≤
      Cardinal.sum (fun i : E => γ (e i)) :=
  (selected_cell_count (restrictedUnion t e h)).le.trans
    ((EffectiveCellularUnion.union_cells_cardinal_le (t ∘ e) h).trans
      (Cardinal.sum_le_sum _ _ hγ))

/-- The original ambient stage equations give the actual whole leg out of the restricted union. -/
theorem incidentStage_toTarget (i : E) (j : O) :
    incidentStage t e h i j ≫ stageToTarget (restrictedUnion t e h) j =
      stageToTarget (t (e i)) j := by
  let m := incidentStage t e h i j
  let a := (selected (restrictedUnion t e h)).comparison.app j
  let l := (imageHistory c).incl.app j
  calc
    _ = m ≫ (a ≫ l) := congrArg (fun k => m ≫ k) (stageToTarget_eq (restrictedUnion t e h) j)
    _ = (m ≫ a) ≫ l := (Category.assoc _ _ _).symm
    _ = (selected (t (e i))).comparison.app j ≫ l :=
      congrArg (fun k => k ≫ l) (incidentStage_ambient t e h i j)
    _ = _ := (stageToTarget_eq (t (e i)) j).symm

/-- Lift the supplied piece-stage factor into the same-stage restricted union under the root. -/
@[implicit_reducible]
def incidentFactor (i : E) (j : O) (b : A ⟶ (t (e i)).complex.F.obj j) :
    (Under.costar D).obj A ⟶ (selected (restrictedUnion t e h)).complex.F.obj j :=
  stageFactor (t (e i)) j b ≫ incidentStage t e h i j

/-- The fixed small bound and the literal whole factorization hold on the same selected union. -/
theorem bounded_incidentFactor {Γ : Cardinal.{w}} (γ : I → Cardinal.{w})
    (hγ : ∀ i : E, Cardinal.mk (t (e i)).complex.Cells ≤ γ (e i))
    (hΓ : Cardinal.sum (fun i : E => γ (e i)) ≤ Γ)
    (i : E) (j : O) (b : A ⟶ (t (e i)).complex.F.obj j)
    (g : (Under.costar D).obj A ⟶ V)
    (hb : b ≫ ((t (e i)).complex.incl.app j ≫ (t (e i)).inclusion) = baseMate g) :
    Cardinal.mk (selected (restrictedUnion t e h)).complex.Cells ≤ Γ ∧
      incidentFactor t e h i j b ≫ stageToTarget (restrictedUnion t e h) j = g := by
  refine ⟨(restricted_count t e h γ hγ).trans hΓ, ?_⟩
  change (stageFactor (t (e i)) j b ≫ incidentStage t e h i j) ≫
    stageToTarget (restrictedUnion t e h) j = g
  rw [Category.assoc, incidentStage_toTarget]
  exact stageFactor_fac (t (e i)) j b g hb

end HomotopicalAlgebra.UnderFreeImageUnionCapture
