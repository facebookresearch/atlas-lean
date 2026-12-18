/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisonArrow

/-!
# Native cokernel preservation criteria under actual coefficient retracts

For an original f with indicated source and image cokernels, native comparison
invertibility is equivalent to preservation of that exact cokernel diagram.
The actual comparison-arrow retract therefore descends preservation and its
precise Iso/Mono/Epi consequences, without an expected comparison isomorphism
or target cokernel model supplied as a hypothesis. This connects the universal
mapped cofork proof to the actual canonical comparison route.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} (r : Retract F G)
  {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)]

/-- **Invertibility of the actual original native cokernel comparison earns preservation.**
For F and original f, native PreservesCokernel.of_iso_comparison gives
preservation of parallelPair(f,0) when κF is an actual isomorphism. The
comparison object is the native original cokernel, not an expected quotient
model or desired preservation result supplied as data.

Source: derived here.
-/
theorem preservesCokernel_of_native_retract_comparison
    [IsIso (cokernelComparison f G)] : PreservesColimit (parallelPair f 0) F := by
  letI := coefficientCokernelComparison_isIso r f
  exact PreservesCokernel.of_iso_comparison (G := F) (f := f)

/-- **Actual nonpreservation of the smaller cokernel obstructs larger comparison invertibility.**
For r and original f, if F does not preserve this cokernel diagram,
an actual IsIso κG would descend through the comparison retract to F
preservation. This contraposition constrains the original canonical comparison
without an expected nonflat target defect or outcome-valued premise.

Source: derived here.
-/
theorem not_isIso_larger_cokernelComparison_of_not_preserves
    (hF : ¬ Nonempty (PreservesColimit (parallelPair f 0) F)) :
    ¬ IsIso (cokernelComparison f G) := by
  intro hG
  letI := hG
  exact hF ⟨preservesCokernel_of_native_retract_comparison r f⟩

end CategoryTheory.Limits.WeightedKernel
