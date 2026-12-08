/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyCokernelEdge

/-!
# Composition of right-exact homology edges

Preservation of the two selected boundary cokernels earns preservation
for the composite functor. Both the opcycles comparison and the actual
homology lift compose in the forward direction, through the intermediate
homology object. These laws follow from quotient and inclusion
characteristics, without assuming preservation of any cycles kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.CokernelEdge

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (S : ShortComplex C) [S.HasHomology]

@[simp]
theorem opcyclesComparison_id : opcyclesComparison (𝟭 C) S = 𝟙 S.opcycles := by
  apply (cancel_epi S.pOpcycles).mp
  simpa only [Functor.id_map, Category.comp_id] using p_comparison (𝟭 C) S

@[simp]
theorem edge_id : edge (𝟭 C) S = 𝟙 S.homology := by
  apply (cancel_mono S.homologyι).mp
  rw [characteristic, opcyclesComparison_id, Category.comp_id]
  rfl

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesColimit (parallelPair S.f 0) F] [(S.map F).HasHomology]
  (G : D ⥤ E) [G.PreservesZeroMorphisms]
  [PreservesColimit (parallelPair (S.map F).f 0) G]

/-- The selected preservation hypotheses for the two stages earn the composite hypothesis. -/
instance preservesBoundaryCokernel_comp : PreservesColimit (parallelPair S.f 0) (F ⋙ G) := by
  let e : parallelPair S.f 0 ⋙ F ≅ parallelPair (F.map S.f) 0 :=
    parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  letI : PreservesColimit (parallelPair S.f 0 ⋙ F) G :=
    preservesColimit_of_iso_diagram G e.symm
  infer_instance

variable [((S.map F).map G).HasHomology]

/-- The actual selected-cokernel comparison composes through the original opcycles. -/
theorem opcyclesComparison_comp : opcyclesComparison (F ⋙ G) S =
    G.map (opcyclesComparison F S) ≫ opcyclesComparison G (S.map F) := by
  apply (cancel_epi ((F ⋙ G).map S.pOpcycles)).mp
  change (F ⋙ G).map S.pOpcycles ≫ opcyclesComparison (F ⋙ G) S =
    G.map (F.map S.pOpcycles) ≫ G.map (opcyclesComparison F S) ≫
      opcyclesComparison G (S.map F)
  rw [p_comparison, ← Category.assoc, ← G.map_comp, p_comparison, p_comparison]
  rfl

/-- Native lifts compose through homology after the first functor. -/
theorem edge_comp : edge (F ⋙ G) S = G.map (edge F S) ≫ edge G (S.map F) := by
  apply (cancel_mono ((S.map F).map G).homologyι).mp
  calc
    _ = G.map (F.map S.homologyι) ≫ G.map (opcyclesComparison F S) ≫
        opcyclesComparison G (S.map F) := by
      rw [characteristic, opcyclesComparison_comp]
      rfl
    _ = G.map (F.map S.homologyι ≫ opcyclesComparison F S) ≫
        opcyclesComparison G (S.map F) := by rw [G.map_comp, Category.assoc]
    _ = G.map (edge F S ≫ (S.map F).homologyι) ≫
        opcyclesComparison G (S.map F) := by rw [characteristic]
    _ = (G.map (edge F S) ≫ edge G (S.map F)) ≫ ((S.map F).map G).homologyι := by
      rw [G.map_comp, Category.assoc, characteristic, Category.assoc]

end CategoryTheory.ShortComplex.CokernelEdge
