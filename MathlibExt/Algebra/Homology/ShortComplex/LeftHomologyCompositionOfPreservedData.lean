/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyComposition

/-!
# Composition comparisons under actual left-homology preservation

The second functor only preserves the actual left homology of the
first image. It need not be exact on the whole category. The
composite's actual left-homology preservation suffices to compare its
native cycles and homology isomorphisms to the two successive native
isomorphisms.

In scalar towers, these three preservation statements are earned
from the pure-complex hypotheses and the actual balanced scalar
composition isomorphism. No scalar-flatness hypothesis is needed.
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
  [G.PreservesLeftHomologyOf (S.map F)] [(F ⋙ G).PreservesLeftHomologyOf S]

/-- The cycles comparison composes using only preservation at the actual two stages. -/
theorem mapCyclesIso_comp_hom_of_preservesLeft :
    (S.mapCyclesIso (F ⋙ G)).hom =
      ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom := by
  letI : Mono (G.map (F.map S.iCycles)) := by
    have hF : F.map S.iCycles = (S.mapCyclesIso F).inv ≫ (S.map F).iCycles := by
      rw [← mapCyclesIso_hom_iCycles S F, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have hG : G.map (S.map F).iCycles =
        ((S.map F).mapCyclesIso G).inv ≫ ((S.map F).map G).iCycles := by
      rw [← mapCyclesIso_hom_iCycles (S.map F) G, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    rw [hF, G.map_comp, hG]
    infer_instance
  apply (cancel_mono (G.map (F.map S.iCycles))).mp
  simp only [Category.assoc, ← G.map_comp, mapCyclesIso_hom_iCycles, Functor.comp_map]

/-- The homology comparison composes without global exactness of the second functor. -/
theorem mapHomologyIso_comp_hom_of_preservesLeft :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  apply (cancel_epi (S.map (F ⋙ G)).homologyπ).mp
  rw [mapHomologyIso_homologyπ]
  rw [Category.assoc, mapHomologyIso_homologyπ, ← Category.assoc, ← G.map_comp,
    mapHomologyIso_homologyπ, G.map_comp, mapCyclesIso_comp_hom_of_preservesLeft]
  simp only [Category.assoc]

/-- The inverse homology comparison has the corresponding actual reverse composition. -/
theorem mapHomologyIso_comp_inv_of_preservesLeft :
    (S.mapHomologyIso (F ⋙ G)).inv =
      G.map (S.mapHomologyIso F).inv ≫ ((S.map F).mapHomologyIso G).inv := by
  apply (cancel_epi (S.mapHomologyIso (F ⋙ G)).hom).mp
  rw [mapHomologyIso_comp_hom_of_preservesLeft]
  simp only [Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id,
    Category.id_comp, Iso.hom_inv_id]

end CategoryTheory.ShortComplex
