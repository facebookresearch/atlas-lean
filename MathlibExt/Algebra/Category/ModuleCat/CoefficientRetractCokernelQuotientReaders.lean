/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisonArrow
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Actual module quotient readers for coefficient-retract cokernel maps

Native ModuleCat.cokernelIsoRangeQuotient identifies coker(Ff) with the original
quotient of F(Y) by range(Ff). The actual coefficient cokernel map induced by
i:F→G then reads [y] as [i_Y(y)] in the original target quotient. Both
coefficient directions retain their actual maps; native quotient characteristics
earn the reader equations without a replacement cokernel or expected model premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uR v

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {R : Type uR} [Ring R] {F G : C ⥤ ModuleCat.{v} R}
  (r : Retract F G) {X Y : C} (f : X ⟶ Y)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- **The actual coefficient inclusion preserves original image relations.**
For y∈range(Ff), write y=Ff(x). Original r.i naturality gives
i_Y(y)=Gf(i_Xx), hence range(Ff)⊆i_Y⁻¹range(Gf). This is the precise
native mapQ containment on original coefficient modules, with no expected
cokernel or quotient comparison result supplied as data.

Source: derived here.
-/
theorem coefficientCokernel_inclusion_range_containment :
    LinearMap.range (F.map f).hom ≤
      (LinearMap.range (G.map f).hom).comap (r.i.app Y).hom := by
  rintro y ⟨x, rfl⟩
  refine ⟨(r.i.app X) x, ?_⟩
  exact (congrArg (fun h => h x) (r.i.naturality f)).symm

/-- **The actual coefficient retraction preserves the original reverse image relations.**
For y∈range(Gf), original r.r naturality writes r_Y(y)=Ff(r_Xx).
Thus native mapQ in the G→F direction has exactly the original range
containment, retaining actual coefficient order without a chosen quotient model
or expected cokernel-isomorphism outcome.

Source: derived here.
-/
theorem coefficientCokernel_retraction_range_containment :
    LinearMap.range (G.map f).hom ≤
      (LinearMap.range (F.map f).hom).comap (r.r.app Y).hom := by
  rintro y ⟨x, rfl⟩
  refine ⟨(r.r.app X) x, ?_⟩
  exact (congrArg (fun h => h x) (r.r.naturality f)).symm

/-- **Native cokernel inclusion reads original quotient representatives by the actual coefficient map.**
For the actual r.i and original f, compose native coker(Ff)→coker(Gf)
with the native range-quotient chart. Precomposition by original cokernel π
shows the reader equals native mapQ(i_Y) after the original source chart.
No replacement quotient, expected reader or coefficient exactness is assumed.

Source: derived here.
-/
theorem coefficientCokernel_inclusion_quotient_reader :
    (coefficientCokernelRetract r f).i ≫ (ModuleCat.cokernelIsoRangeQuotient (G.map f)).hom =
      (ModuleCat.cokernelIsoRangeQuotient (F.map f)).hom ≫
        ModuleCat.ofHom ((LinearMap.range (F.map f).hom).mapQ
          (LinearMap.range (G.map f).hom) (r.i.app Y).hom
          (coefficientCokernel_inclusion_range_containment r f)) := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  simp only [Category.assoc, cokernel.π_map_assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rfl

/-- **Native cokernel retraction reads original quotient representatives in the reverse direction.**
For actual r.r and f, the G→F native cokernel map under the original
range-quotient charts is native mapQ(r_Y). Its exact containment was earned
from original naturality, so the reader equation preserves actual coefficient
maps without an expected quotient comparison outcome premise.

Source: derived here.
-/
theorem coefficientCokernel_retraction_quotient_reader :
    (coefficientCokernelRetract r f).r ≫ (ModuleCat.cokernelIsoRangeQuotient (F.map f)).hom =
      (ModuleCat.cokernelIsoRangeQuotient (G.map f)).hom ≫
        ModuleCat.ofHom ((LinearMap.range (G.map f).hom).mapQ
          (LinearMap.range (F.map f).hom) (r.r.app Y).hom
          (coefficientCokernel_retraction_range_containment r f)) := by
  apply (cancel_epi (cokernel.π (G.map f))).mp
  simp only [Category.assoc, cokernel.π_map_assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rfl

end CategoryTheory.Limits.WeightedKernel
