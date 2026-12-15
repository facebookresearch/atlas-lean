/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.Functor

/-! # Identity and composition of canonical finite homology comparisons

The cycle comparisons are characterized by the original native cycle
inclusions. Their composition follows by cancellation of the exact mapped
inclusion. The homology comparisons are then characterized by the original
epic cycle-class projections. These equations retain the native comparisons
and make no new choice of homology data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE w

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The native identity coefficient comparison is the original cycle identity. -/
theorem nativeMapCyclesIso_id_hom (S : ShortComplex C) :
    (S.mapCyclesIso (𝟭 C)).hom = 𝟙 S.cycles := by
  apply (cancel_mono S.iCycles).1
  simpa only [Category.id_comp] using
    ShortComplex.mapCyclesIso_hom_iCycles S (𝟭 C)

/-- The native identity homology comparison is the original homology identity. -/
theorem nativeMapHomologyIso_id_hom (S : ShortComplex C) :
    (S.mapHomologyIso (𝟭 C)).hom = 𝟙 S.homology := by
  apply (cancel_epi S.homologyπ).1
  have h := ShortComplex.homologyπ_comp_mapHomologyIso_hom S (𝟭 C)
  rw [nativeMapCyclesIso_id_hom, Category.id_comp] at h
  simpa only [Category.comp_id] using h

variable (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (F.map f) :=
  preserves_mono_of_preservesLimit F f

local instance {X Y : D} (f : X ⟶ Y) [Mono f] : Mono (G.map f) :=
  preserves_mono_of_preservesLimit G f

/-- The direct composite-functor cycle comparison is the two original native comparisons. -/
theorem nativeMapCyclesIso_comp_hom (S : ShortComplex C) :
    (S.mapCyclesIso (F ⋙ G)).hom =
      ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom := by
  apply (cancel_mono (G.map (F.map S.iCycles))).1
  simp only [Category.assoc]
  rw [ShortComplex.mapCyclesIso_hom_iCycles, ← G.map_comp,
    ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.mapCyclesIso_hom_iCycles]

/-- The direct composite-functor homology comparison is the original native two-step comparison. -/
theorem nativeMapHomologyIso_comp_hom (S : ShortComplex C) :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  apply (cancel_epi ((S.map (F ⋙ G)).homologyπ)).1
  simp only [Category.assoc]
  rw [ShortComplex.homologyπ_comp_mapHomologyIso_hom]
  rw [← Category.assoc, ShortComplex.homologyπ_comp_mapHomologyIso_hom,
    Category.assoc, ← G.map_comp, ShortComplex.homologyπ_comp_mapHomologyIso_hom, G.map_comp]
  rw [nativeMapCyclesIso_comp_hom, Category.assoc]

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {κ : Type w} {c : ComplexShape κ}

/-- The canonical degreewise identity homology comparison is the original identity. -/
theorem nativeMapHomologyFunctorIso_id_hom (K : HomologicalComplex C c) (pq : κ) :
    ((mapHomologyFunctorIso pq (𝟭 C)).app K).hom = 𝟙 (K.homology pq) := by
  exact ShortComplex.nativeMapHomologyIso_id_hom (K.sc pq)

/-- The canonical degreewise composite homology comparison is the original two-step comparison. -/
theorem nativeMapHomologyFunctorIso_comp_hom (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesHomology] [G.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : HomologicalComplex C c) (pq : κ) :
    ((mapHomologyFunctorIso pq (F ⋙ G)).app K).hom =
      ((mapHomologyFunctorIso pq G).app ((F.mapHomologicalComplex c).obj K)).hom ≫
        G.map ((mapHomologyFunctorIso pq F).app K).hom := by
  exact ShortComplex.nativeMapHomologyIso_comp_hom F G (K.sc pq)

end HomologicalComplex

