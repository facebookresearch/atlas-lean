/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyLeftExact

/-!
# Forward edges from an actually preserved cycles kernel

Only preservation of the selected second-map kernel is required for the
native cycles comparison and forward homology descent. The construction
is natural in the complex and functor variables. For a genuinely
left-exact functor it is the retained canonical edge, with the same
original projection characteristic. No new homology object is defined.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelEdge

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology]
  [PreservesLimit (parallelPair S.g 0) F]

/-- The actual preserved cycles kernel supplies the inverse native comparison. -/
def cyclesComparison : (S.map F).cycles ⟶ F.obj S.cycles := by
  let c := KernelFork.ofι S.iCycles S.iCycles_g
  let h : IsLimit (c.map F) := KernelFork.mapIsLimit c S.cyclesIsKernel F
  exact h.lift (KernelFork.ofι (S.map F).iCycles (S.map F).iCycles_g)

@[reassoc (attr := simp)]
theorem cyclesComparison_i : cyclesComparison F S ≫ F.map S.iCycles = (S.map F).iCycles := by
  let c := KernelFork.ofι S.iCycles S.iCycles_g
  let h : IsLimit (c.map F) := KernelFork.mapIsLimit c S.cyclesIsKernel F
  exact Fork.IsLimit.lift_ι (t := KernelFork.ofι (S.map F).iCycles (S.map F).iCycles_g) h

private instance imageCycles_i_mono : Mono (F.map S.iCycles) :=
  mono_of_isLimit_fork (KernelFork.mapIsLimit (KernelFork.ofι S.iCycles S.iCycles_g) S.cyclesIsKernel F)

/-- The actual selected kernel preservation earns the cycles comparison isomorphism. -/
instance cyclesComparison_isIso : IsIso (cyclesComparison F S) := by
  let h := KernelFork.mapIsLimit (KernelFork.ofι S.iCycles S.iCycles_g) S.cyclesIsKernel F
  let e := (S.map F).isoCyclesOfIsLimit h
  have he : cyclesComparison F S = e.inv := by
    apply (cancel_mono (F.map S.iCycles)).mp
    exact (cyclesComparison_i F S).trans ((S.map F).isoCyclesOfIsLimit_inv_ι h).symm
  rw [he]
  infer_instance

@[reassoc]
theorem toCycles_comparison : (S.map F).toCycles ≫ cyclesComparison F S = F.map S.toCycles := by
  apply (cancel_mono (F.map S.iCycles)).mp
  rw [Category.assoc, cyclesComparison_i, (S.map F).toCycles_i,
    ← F.map_comp, S.toCycles_i]
  rfl

/-- The original boundaries are killed by the actual cycles-to-homology composite. -/
theorem kills_boundaries : (S.map F).toCycles ≫
    (cyclesComparison F S ≫ F.map S.homologyπ) = 0 := by
  rw [← Category.assoc, toCycles_comparison, ← F.map_comp,
    S.toCycles_comp_homologyπ, F.map_zero]

/-- Native homology descent gives the actual forward edge under only selected kernel preservation. -/
def edge : (S.map F).homology ⟶ F.obj S.homology :=
  (S.map F).descHomology (cyclesComparison F S ≫ F.map S.homologyπ) (kills_boundaries F S)

@[reassoc]
theorem characteristic : (S.map F).homologyπ ≫ edge F S =
    cyclesComparison F S ≫ F.map S.homologyπ := (S.map F).π_descHomology _ _

/-- Global left exactness recovers the existing cycles comparison without changing its statement. -/
theorem cyclesComparison_eq_leftExact [PreservesFiniteLimits F] :
    cyclesComparison F S = ShortComplex.leftExactCyclesComparison F S := by
  apply (cancel_mono (F.map S.iCycles)).mp
  rw [cyclesComparison_i, ShortComplex.leftExactCyclesComparison_i]

/-- Global left exactness recovers the retained original canonical forward edge. -/
theorem edge_eq_leftExact [PreservesFiniteLimits F] : edge F S = ShortComplex.leftExactHomologyEdge F S := by
  apply (cancel_epi (S.map F).homologyπ).mp
  rw [characteristic, ShortComplex.leftExactHomologyEdge_characteristic,
    cyclesComparison_eq_leftExact]

variable (T : ShortComplex C) [T.HasHomology] [(T.map F).HasHomology]
  [PreservesLimit (parallelPair T.g 0) F] (φ : S ⟶ T)

/-- Actual selected-kernel comparisons are natural in short-complex maps. -/
@[reassoc]
theorem cyclesComparison_map_naturality :
    cyclesMap (F.mapShortComplex.map φ) ≫ cyclesComparison F T =
      cyclesComparison F S ≫ F.map (cyclesMap φ) := by
  apply (cancel_mono (F.map T.iCycles)).mp
  rw [Category.assoc, cyclesComparison_i, cyclesMap_i, Category.assoc,
    ← F.map_comp, cyclesMap_i, F.map_comp, ← Category.assoc, cyclesComparison_i]
  rfl

/-- The actual selected-kernel forward edge is natural in the original short complex. -/
@[reassoc]
theorem edge_map_naturality : homologyMap (F.mapShortComplex.map φ) ≫ edge F T =
    edge F S ≫ F.map (homologyMap φ) := by
  apply (cancel_epi (S.map F).homologyπ).mp
  rw [← Category.assoc, homologyπ_naturality, Category.assoc, characteristic,
    ← Category.assoc, cyclesComparison_map_naturality, Category.assoc,
    ← F.map_comp, ← homologyπ_naturality, F.map_comp, ← Category.assoc, characteristic,
    Category.assoc]

variable (G : C ⥤ D) [G.PreservesZeroMorphisms]
  [(S.map G).HasHomology] [PreservesLimit (parallelPair S.g 0) G] (τ : F ⟶ G)

/-- Actual selected-kernel comparisons respect natural transformations of functors. -/
@[reassoc]
theorem cyclesComparison_naturality : cyclesMap (S.mapNatTrans τ) ≫ cyclesComparison G S =
    cyclesComparison F S ≫ τ.app S.cycles := by
  apply (cancel_mono (G.map S.iCycles)).mp
  rw [Category.assoc, cyclesComparison_i, cyclesMap_i, Category.assoc,
    ← τ.naturality, ← Category.assoc, cyclesComparison_i]
  rfl

/-- The native descended edge respects the actual functor-transformation square. -/
@[reassoc]
theorem edge_naturality : homologyMap (S.mapNatTrans τ) ≫ edge G S =
    edge F S ≫ τ.app S.homology := by
  apply (cancel_epi (S.map F).homologyπ).mp
  rw [← Category.assoc, homologyπ_naturality, Category.assoc, characteristic,
    ← Category.assoc, cyclesComparison_naturality, Category.assoc, ← τ.naturality,
    ← Category.assoc, characteristic, Category.assoc]

end CategoryTheory.ShortComplex.KernelEdge
