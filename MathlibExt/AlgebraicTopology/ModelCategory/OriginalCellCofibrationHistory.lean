/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularSource
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Cofibrations in an original generating-cell history

The literal chosen generating arrows are cofibrations by their original RLP
dictionary. Coproducts, pushouts and transfinite composition then give the
cofibration property for every original stage map and endpoint leg.
-/


@[expose] public section

set_option autoImplicit false
noncomputable section

universe w u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.OriginalCellCofibrationHistory

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

local instance cofibrationsCoproducts : (cofibrations C).IsStableUnderCoproducts.{w} := by
  rw [← trivialFibrations_llp]
  infer_instance

local instance cofibrationsTransfinite :
    (cofibrations C).IsStableUnderTransfiniteComposition.{w} := by
  rw [← trivialFibrations_llp]
  infer_instance

include d in
/-- A literal original I-label is a cofibration by the chosen I-RLP dictionary. -/
theorem generator (p : d.I.toSet) : cofibrations C p.1.hom := by
  have h := d.I.le_llp_rlp p.1.hom p.2
  rwa [d.I_rlp, trivialFibrations_llp] at h

variable {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)

/-- The same original diagram is a transfinite composition of actual cofibrations. -/
def history : (cofibrations C).TransfiniteCompositionOfShape O f :=
  (c.transfiniteCompositionOfShape' (fun z => generator d z.i)).ofLE
    ((pushouts_monotone ((cofibrations C).coproducts_le.{w})).trans
      (cofibrations C).pushouts_le)

/-- Every original stage map is a cofibration. -/
theorem map_cofibration {i i' : O} (u : i ⟶ i') : cofibrations C (c.F.map u) :=
  (history d c).mem_map u

/-- Every original endpoint leg is a cofibration. -/
theorem inclusion_cofibration (j : O) : cofibrations C (c.incl.app j) :=
  (history d c).mem_incl_app j

include d in
/-- Effectiveness makes every original stage map monic without a compactness hypothesis. -/
theorem map_mono (heff : EffectiveCofibrations C) {i i' : O} (u : i ⟶ i') :
    Mono (c.F.map u) :=
  heff.mono_of_cofibration _ (map_cofibration d c u)

end HomotopicalAlgebra.OriginalCellCofibrationHistory
