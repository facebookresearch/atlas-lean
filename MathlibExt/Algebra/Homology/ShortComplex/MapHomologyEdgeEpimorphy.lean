/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyKernelEdge

/-!
# Epimorphy of the actual forward homology edge

The native mapped cycles-to-homology projection is epimorphic, while
the selected-kernel cycles comparison is invertible. The projection
characteristic therefore proves that the actual forward edge is
epimorphic exactly when the original homology projection stays
epimorphic under the functor. Left exactness alone does not supply
this latter property.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelEdge

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (S : ShortComplex C)
  [S.HasHomology] [(S.map F).HasHomology] [PreservesLimit (parallelPair S.g 0) F]

/-- The genuine edge is epi precisely when the actual original projection remains epi. -/
theorem edge_epi_iff : Epi (edge F S) ↔ Epi (F.map S.homologyπ) := by
  constructor
  · intro h
    letI := h
    refine ⟨fun {X} a b hab => ?_⟩
    apply (cancel_epi (edge F S)).mp
    apply (cancel_epi (S.map F).homologyπ).mp
    simpa only [← Category.assoc, characteristic, Category.assoc]
      using congrArg (fun k : F.obj S.cycles ⟶ X => cyclesComparison F S ≫ k) hab
  · intro h
    letI := h
    refine ⟨fun {X} a b hab => ?_⟩
    apply (cancel_epi (F.map S.homologyπ)).mp
    apply (cancel_epi (cyclesComparison F S)).mp
    simpa only [← Category.assoc, characteristic, Category.assoc]
      using congrArg (fun k : (S.map F).homology ⟶ X => (S.map F).homologyπ ≫ k) hab

end CategoryTheory.ShortComplex.KernelEdge

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology]

/-- The original left-exact edge has the same actual epimorphy criterion. -/
theorem leftExactHomologyEdge_epi_iff : Epi (leftExactHomologyEdge F S) ↔ Epi (F.map S.homologyπ) := by
  rw [← KernelEdge.edge_eq_leftExact F S]
  exact KernelEdge.edge_epi_iff F S

end CategoryTheory.ShortComplex
