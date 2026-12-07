/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyNatTrans
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyComparison

/-!
# Composition of native left-homology comparisons

An exact second functor preserves the actual left homology data
already preserved by the first functor. The canonical cycles and
homology comparisons for their composition are the compositions of
the canonical comparisons. These identities use the native cycle
inclusions and native homology projections.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Abelian E]
  (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [G.Additive] [F.PreservesLeftHomologyOf S]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact follow-up functor preserves the actual left homology data of the first image. -/
theorem comp_preservesLeftHomology : (F ⋙ G).PreservesLeftHomologyOf S := by
  refine ⟨fun h => ?_⟩
  letI : h.IsPreservedBy F := infer_instance
  exact { g := by infer_instance, f' := by infer_instance }

local instance : (F ⋙ G).PreservesLeftHomologyOf S := comp_preservesLeftHomology S F G

/-- The actual cycles comparison for composition uses the two native comparisons. -/
theorem mapCyclesIso_comp_hom :
    (S.mapCyclesIso (F ⋙ G)).hom =
      ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom := by
  letI : Mono (F.map S.iCycles) := by
    have h : F.map S.iCycles = (S.mapCyclesIso F).inv ≫ (S.map F).iCycles := by
      rw [← mapCyclesIso_hom_iCycles S F, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    rw [h]
    infer_instance
  apply (cancel_mono (G.map (F.map S.iCycles))).mp
  simp only [Category.assoc, ← G.map_comp, mapCyclesIso_hom_iCycles, Functor.comp_map]

/-- The native homology comparison for composition uses the two actual native comparisons. -/
theorem mapHomologyIso_comp_hom :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  apply (cancel_epi (S.map (F ⋙ G)).homologyπ).mp
  rw [mapHomologyIso_homologyπ]
  rw [Category.assoc, mapHomologyIso_homologyπ, ← Category.assoc, ← G.map_comp,
    mapHomologyIso_homologyπ, G.map_comp, mapCyclesIso_comp_hom]
  simp only [Category.assoc]

/-- The inverse native homology comparison retains the inverse order of the actual factors. -/
theorem mapHomologyIso_comp_inv :
    (S.mapHomologyIso (F ⋙ G)).inv =
      G.map (S.mapHomologyIso F).inv ≫ ((S.map F).mapHomologyIso G).inv := by
  apply (cancel_epi (S.mapHomologyIso (F ⋙ G)).hom).mp
  rw [mapHomologyIso_comp_hom]
  simp only [Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.id_comp,
    Iso.hom_inv_id]

/-- The inverse cycles comparison also retains the inverse order of the actual factors. -/
theorem mapCyclesIso_comp_inv :
    (S.mapCyclesIso (F ⋙ G)).inv =
      G.map (S.mapCyclesIso F).inv ≫ ((S.map F).mapCyclesIso G).inv := by
  apply (cancel_epi (S.mapCyclesIso (F ⋙ G)).hom).mp
  rw [mapCyclesIso_comp_hom]
  simp only [Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.id_comp,
    Iso.hom_inv_id]

end CategoryTheory.ShortComplex
