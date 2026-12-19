/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyLeftExact

/-!
# Composition of actual left-exact homology edges

The canonical preserved-kernel comparison and the canonical forward
homology edge respect the identity and composition of zero-preserving
left-exact functors. These laws are proved from their existing native
cycles and homology-projection characteristics, without preservation
of homology or cokernels by either functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (S : ShortComplex C) [S.HasHomology]

/-- The actual identity cycles comparison is the identity morphism. -/
theorem leftExactCyclesComparison_id : leftExactCyclesComparison (𝟭 C) S = 𝟙 S.cycles := by
  apply (cancel_mono S.iCycles).mp
  simpa only [Functor.id_map, Category.id_comp] using leftExactCyclesComparison_i (𝟭 C) S

/-- The actual identity homology edge is the identity morphism. -/
theorem leftExactHomologyEdge_id : leftExactHomologyEdge (𝟭 C) S = 𝟙 S.homology := by
  apply (cancel_epi S.homologyπ).mp
  simpa only [leftExactCyclesComparison_id, Functor.id_map, Category.id_comp, Category.comp_id]
    using leftExactHomologyEdge_characteristic (𝟭 C) S

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  (G : D ⥤ E) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
  [(S.map F).HasHomology] [(S.map (F ⋙ G)).HasHomology]

/-- Two actual left-exact functors compose their canonical preserved-kernel comparisons. -/
theorem leftExactCyclesComparison_comp :
    leftExactCyclesComparison (F ⋙ G) S =
      leftExactCyclesComparison G (S.map F) ≫ G.map (leftExactCyclesComparison F S) := by
  apply (cancel_mono ((F ⋙ G).map S.iCycles)).mp
  rw [leftExactCyclesComparison_i, Category.assoc]
  change (S.map (F ⋙ G)).iCycles =
    leftExactCyclesComparison G (S.map F) ≫ G.map (leftExactCyclesComparison F S) ≫
      G.map (F.map S.iCycles)
  rw [← G.map_comp, leftExactCyclesComparison_i, leftExactCyclesComparison_i]

/-- The genuine forward edge composes through the actual intermediate complex homology. -/
theorem leftExactHomologyEdge_comp :
    leftExactHomologyEdge (F ⋙ G) S =
      leftExactHomologyEdge G (S.map F) ≫ G.map (leftExactHomologyEdge F S) := by
  apply (cancel_epi (S.map (F ⋙ G)).homologyπ).mp
  calc
    _ = leftExactCyclesComparison (F ⋙ G) S ≫ (F ⋙ G).map S.homologyπ :=
      leftExactHomologyEdge_characteristic (F ⋙ G) S
    _ = leftExactCyclesComparison G (S.map F) ≫
        G.map (leftExactCyclesComparison F S) ≫ G.map (F.map S.homologyπ) := by
      rw [leftExactCyclesComparison_comp, Category.assoc]
    _ = leftExactCyclesComparison G (S.map F) ≫
        G.map (leftExactCyclesComparison F S ≫ F.map S.homologyπ) := by
      rw [G.map_comp]
    _ = leftExactCyclesComparison G (S.map F) ≫
        G.map ((S.map F).homologyπ ≫ leftExactHomologyEdge F S) := by
      rw [← leftExactHomologyEdge_characteristic F S]
    _ = (leftExactCyclesComparison G (S.map F) ≫ G.map (S.map F).homologyπ) ≫
        G.map (leftExactHomologyEdge F S) := by rw [G.map_comp, ← Category.assoc]
    _ = ((S.map (F ⋙ G)).homologyπ ≫ leftExactHomologyEdge G (S.map F)) ≫
        G.map (leftExactHomologyEdge F S) := by
      rw [leftExactHomologyEdge_characteristic G (S.map F)]
    _ = (S.map (F ⋙ G)).homologyπ ≫
        (leftExactHomologyEdge G (S.map F) ≫ G.map (leftExactHomologyEdge F S)) :=
      Category.assoc _ _ _

end CategoryTheory.ShortComplex
