/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`Mathlib/Topology/Gluing.lean` (Mathlib):
Repository: https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2021 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Andrew Yang
-/
module

public import Mathlib.CategoryTheory.GlueData

/-!
# Transition and colimit maps of ordinary gluing data

For a category `C` and `D : GlueData C`, the triple-transition equations retain the monic
maps, diagonal isomorphisms, overlap pullbacks and cocycle laws of `D`. The coproduct chart
map is epic when the particular chart coproduct and gluing multicoequalizer exist; no
coproduct of overlaps or category-wide colimit hypothesis is imposed.
-/

@[expose] public section

namespace CategoryTheory.GlueData

open Limits

universe v u

variable {C : Type u} [Category.{v} C] (D : GlueData C)

/-- For `D : GlueData C` in a category `C`, the map
`D.t' j i k : pullback (D.f j i) (D.f j k) ⟶ pullback (D.f i k) (D.f i j)` satisfies
`t' j i k ≫ fst ≫ f i k = fst ≫ t j i ≫ f i j`. All pullbacks and transition laws are
those supplied by `D`. -/
@[reassoc]
theorem tripleFirst_image (i j k : D.J) :
    D.t' j i k ≫ pullback.fst (D.f i k) (D.f i j) ≫ D.f i k =
      pullback.fst (D.f j i) (D.f j k) ≫ D.t j i ≫ D.f i j := by
  rw [← D.t_fac_assoc]
  congr 1
  exact pullback.condition

/-- For `D : GlueData C` in a category `C`, its triple transition satisfies
`t' j i k ≫ fst ≫ t i k ≫ f k i = snd ≫ t j k ≫ f k j`, with source
`pullback (D.f j i) (D.f j k)` and target `D.U k`. The monic overlap maps, chosen
pullbacks and cocycle laws are those of `D`. -/
@[reassoc]
theorem tripleSecond_image (i j k : D.J) :
    D.t' j i k ≫ pullback.fst (D.f i k) (D.f i j) ≫ D.t i k ≫ D.f k i =
      pullback.snd (D.f j i) (D.f j k) ≫ D.t j k ≫ D.f k j := by
  rw [← D.t_fac_assoc]
  apply @Epi.left_cancellation _ _ _ _ (D.t' k j i)
  rw [D.cocycle_assoc, D.t_fac_assoc, D.t_inv_assoc]
  exact pullback.condition.symm

variable [HasMulticoequalizer D.diagram] [HasCoproduct D.U]

/-- For `D : GlueData C` in a category `C`, given the selected
`[HasMulticoequalizer D.diagram]` and `[HasCoproduct D.U]`, the chart map
`Sigma.desc D.ι : ∐ D.U ⟶ D.glued` is epic. No coproduct of overlaps,
category-wide colimits or nonempty index type is required. -/
instance epi_sigmaDesc_ι : Epi (Sigma.desc D.ι) := by
  constructor
  intro X f g h
  apply Multicoequalizer.hom_ext D.diagram f g
  intro i
  have hi := congrArg (fun k ↦ Sigma.ι D.U i ≫ k) h
  have hs : Sigma.ι D.U i ≫ Sigma.desc D.ι = D.ι i := Sigma.ι_comp_desc D.ι i
  have hf : Sigma.ι D.U i ≫ (Sigma.desc D.ι ≫ f) = D.ι i ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ f) hs)
  have hg : Sigma.ι D.U i ≫ (Sigma.desc D.ι ≫ g) = D.ι i ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ g) hs)
  exact hf.symm.trans (hi.trans hg)

end CategoryTheory.GlueData
