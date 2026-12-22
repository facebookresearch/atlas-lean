/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Homology edges from a preserved boundary cokernel

For a zero-preserving functor F, preservation of the single cokernel of
S.f identifies F(opcycles(S)) with opcycles(F(S)). The native homology
inclusion then lifts to F(H(S)) → H(F(S)). Preservation of the cycles
kernel is unnecessary for this map. The construction uses the native
opcycles isomorphism and native homology lift, without changing the
short complex or its chosen homology.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.CokernelEdge

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology]
  [PreservesColimit (parallelPair S.f 0) F]

/-- The native preserved cokernel identifies the two actual opcycles objects. -/
def opcyclesIso : F.obj S.opcycles ≅ (S.map F).opcycles := by
  let c := CokernelCofork.ofπ S.pOpcycles S.f_pOpcycles
  let h := CokernelCofork.mapIsColimit c S.opcyclesIsCokernel F
  exact (S.map F).isoOpcyclesOfIsColimit h

/-- The selected-cokernel comparison has the direction needed for the homology lift. -/
def opcyclesComparison : F.obj S.opcycles ⟶ (S.map F).opcycles := (opcyclesIso F S).hom

instance opcyclesComparison_isIso : IsIso (opcyclesComparison F S) := by
  change IsIso (opcyclesIso F S).hom
  infer_instance

instance mappedProjection_epi : Epi (F.map S.pOpcycles) :=
  epi_of_isColimit_cofork (CokernelCofork.mapIsColimit
    (CokernelCofork.ofπ S.pOpcycles S.f_pOpcycles) S.opcyclesIsCokernel F)

@[reassoc (attr := simp)]
theorem p_comparison : F.map S.pOpcycles ≫ opcyclesComparison F S = (S.map F).pOpcycles := by
  let c := CokernelCofork.ofπ S.pOpcycles S.f_pOpcycles
  let h := CokernelCofork.mapIsColimit c S.opcyclesIsCokernel F
  exact (S.map F).π_isoOpcyclesOfIsColimit_hom h

@[reassoc]
theorem comparison_fromOpcycles :
    opcyclesComparison F S ≫ (S.map F).fromOpcycles = F.map S.fromOpcycles := by
  apply (cancel_epi (F.map S.pOpcycles)).mp
  rw [← Category.assoc, p_comparison, (S.map F).p_fromOpcycles,
    ← F.map_comp, S.p_fromOpcycles]
  rfl

/-- The original homology inclusion remains a cycle after the opcycles comparison. -/
theorem kills_coboundary :
    (F.map S.homologyι ≫ opcyclesComparison F S) ≫ (S.map F).fromOpcycles = 0 := by
  rw [Category.assoc, comparison_fromOpcycles, ← F.map_comp,
    S.homologyι_comp_fromOpcycles, F.map_zero]

/-- The actual right-exact edge requires only the selected boundary cokernel. -/
def edge : F.obj S.homology ⟶ (S.map F).homology :=
  (S.map F).liftHomology (F.map S.homologyι ≫ opcyclesComparison F S) (kills_coboundary F S)

@[reassoc]
theorem characteristic : edge F S ≫ (S.map F).homologyι =
    F.map S.homologyι ≫ opcyclesComparison F S := (S.map F).liftHomology_ι _ _

variable (T : ShortComplex C) [T.HasHomology] [(T.map F).HasHomology]
  [PreservesColimit (parallelPair T.f 0) F] (φ : S ⟶ T)

/-- The selected-cokernel comparison respects actual short-complex maps. -/
@[reassoc]
theorem opcyclesComparison_map_naturality :
    F.map (opcyclesMap φ) ≫ opcyclesComparison F T =
      opcyclesComparison F S ≫ opcyclesMap (F.mapShortComplex.map φ) := by
  apply (cancel_epi (F.map S.pOpcycles)).mp
  rw [← Category.assoc, ← F.map_comp, p_opcyclesMap, F.map_comp, Category.assoc,
    p_comparison, ← Category.assoc, p_comparison, p_opcyclesMap]
  rfl

/-- The lifted homology edge respects the original short-complex morphism. -/
@[reassoc]
theorem edge_map_naturality :
    F.map (homologyMap φ) ≫ edge F T = edge F S ≫ homologyMap (F.mapShortComplex.map φ) := by
  apply (cancel_mono (T.map F).homologyι).mp
  rw [Category.assoc, characteristic, ← Category.assoc, ← F.map_comp,
    homologyι_naturality, F.map_comp, Category.assoc, opcyclesComparison_map_naturality,
    ← Category.assoc, ← characteristic, Category.assoc, homologyι_naturality]

variable (G : C ⥤ D) [G.PreservesZeroMorphisms]
  [(S.map G).HasHomology] [PreservesColimit (parallelPair S.f 0) G] (τ : F ⟶ G)

/-- The comparison also respects natural transformations of the functor. -/
@[reassoc]
theorem opcyclesComparison_naturality :
    τ.app S.opcycles ≫ opcyclesComparison G S =
      opcyclesComparison F S ≫ opcyclesMap (S.mapNatTrans τ) := by
  apply (cancel_epi (F.map S.pOpcycles)).mp
  rw [← Category.assoc, τ.naturality, Category.assoc, p_comparison,
    ← Category.assoc, p_comparison, p_opcyclesMap]
  rfl

/-- The right-exact edge is natural in the functor as well as the short complex. -/
@[reassoc]
theorem edge_naturality : τ.app S.homology ≫ edge G S =
    edge F S ≫ homologyMap (S.mapNatTrans τ) := by
  apply (cancel_mono (S.map G).homologyι).mp
  rw [Category.assoc, characteristic, ← Category.assoc, ← τ.naturality,
    Category.assoc, opcyclesComparison_naturality, ← Category.assoc,
    ← characteristic, Category.assoc, homologyι_naturality]

end CategoryTheory.ShortComplex.CokernelEdge
