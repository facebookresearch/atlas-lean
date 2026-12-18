/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelPreservation

/-!
# Actual cokernel objects and canonical comparisons under coefficient retracts

For original f:X→Y and a natural coefficient retract F◁G, native
cokernel.map of the actual inclusion/retraction components gives a retract
coker(Ff)◁coker(Gf). The native comparisons have the opposite direction
coker(Ff)→F(coker f); their actual naturality gives a retract of comparison
arrows. No expected comparison isomorphism or desired cokernel model is supplied.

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

/-- **Actual coefficient components retract the native original image cokernel objects.**
For r:F◁G, native cokernel.map of r.i(X),r.i(Y) and reverse r.r
components gives coker(Ff)◁coker(Gf). Original naturality supplies both
squares; the actual i;r=id equations give the cokernel retract identity by
native epimorphic cokernel projections, with no expected target isomorphism.

Source: derived here.
-/
def coefficientCokernelRetract : Retract (cokernel (F.map f)) (cokernel (G.map f)) where
  i := cokernel.map (F.map f) (G.map f) (r.i.app X) (r.i.app Y) (r.i.naturality f)
  r := cokernel.map (G.map f) (F.map f) (r.r.app X) (r.r.app Y) (r.r.naturality f)
  retract := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc,
      Retract.retract_app, Category.comp_id, Category.id_comp]

/-- **The actual coefficient inclusion gives the original cokernel-comparison square.**
For original r.i:F→G, native comparison κF:coker(Ff)→F(coker f)
then i_Q equals the native cokernel map of i then κG. Precompose by
actual cokernel.π(Ff), use native comparison characteristics and original
naturality on πf. The original comparison direction and targets are retained.

Source: derived here.
-/
theorem cokernelComparison_coefficientInclusion :
    cokernelComparison f F ≫ r.i.app (cokernel f) =
      (coefficientCokernelRetract r f).i ≫ cokernelComparison f G := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  simp only [Category.assoc, cokernel.π_map_assoc, π_comp_cokernelComparison, π_comp_cokernelComparison_assoc]
  exact r.i.naturality (cokernel.π f)

/-- **The actual coefficient retraction gives the reverse cokernel-comparison square.**
For original r.r:G→F, native comparison κG then r_Q equals the reverse
native cokernel map then κF. Original naturality on the actual πf and
native cokernel characteristics earn the square, without expected comparison
outcome equations or a target kernel model supplied as data.

Source: derived here.
-/
theorem cokernelComparison_coefficientRetraction :
    cokernelComparison f G ≫ r.r.app (cokernel f) =
      (coefficientCokernelRetract r f).r ≫ cokernelComparison f F := by
  apply (cancel_epi (cokernel.π (G.map f))).mp
  simp only [Category.assoc, cokernel.π_map_assoc, π_comp_cokernelComparison, π_comp_cokernelComparison_assoc]
  exact r.r.naturality (cokernel.π f)

end CategoryTheory.Limits.WeightedKernel
