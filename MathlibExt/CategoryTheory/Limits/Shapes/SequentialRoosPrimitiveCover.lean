/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTermNaturality

/-!
# Original product primitives on one natural epimorphic cover

Pulling back the original product quotient along the chosen limit-to-product
map gives one epimorphic cover of the original limit. Its first projection
is the actual product primitive. The original difference lies in the kernel
of the product quotient, so native exact product-row data lift it uniquely
through the original product inclusion. These maps preserve arbitrary
short-complex coefficients and the positive connecting reader.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- The native pullback of the original product quotient along the actual limit cone. -/
def sequentialRoosPrimitiveObject (S : ShortComplex (ℕᵒᵖ ⥤ C)) : C :=
  pullback (sequentialProductMap S.g) (sequentialLimitToProduct S.X₃)

/-- The actual second pullback projection covers the original chosen limit. -/
abbrev sequentialRoosPrimitiveCover (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialRoosPrimitiveObject S ⟶ limit S.X₃ :=
  pullback.snd (sequentialProductMap S.g) (sequentialLimitToProduct S.X₃)

/-- The actual first pullback projection is the original product primitive. -/
abbrev sequentialRoosPrimitiveLift (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialRoosPrimitiveObject S ⟶ sequentialProduct S.X₂ :=
  pullback.fst (sequentialProductMap S.g) (sequentialLimitToProduct S.X₃)

@[reassoc]
theorem sequentialRoosPrimitiveLift_g (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialRoosPrimitiveLift S ≫ sequentialProductMap S.g =
      sequentialRoosPrimitiveCover S ≫ sequentialLimitToProduct S.X₃ :=
  pullback.condition

/-- Exact products make the displayed original cover epic. -/
theorem sequentialRoosPrimitiveCover_epi (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) : Epi (sequentialRoosPrimitiveCover S) := by
  haveI : Epi (sequentialProductMap S.g) := (sequentialProduct_shortExact S hS).epi_g
  exact Abelian.epi_pullback_of_epi_f _ _

/-- The actual primitive difference is killed by the original product quotient. -/
theorem sequentialRoosPrimitiveLift_closed (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    (sequentialRoosPrimitiveLift S ≫ sequentialDifference S.X₂) ≫
        sequentialProductMap S.g = 0 := by
  rw [Category.assoc, ← sequentialDifference_naturality, ← Category.assoc,
    sequentialRoosPrimitiveLift_g, Category.assoc,
    sequentialLimitToProduct_comp_difference, comp_zero]

/-- Native kernel exactness gives the unique original coefficient on that same cover. -/
def sequentialRoosPrimitiveCoefficient (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    sequentialRoosPrimitiveObject S ⟶ sequentialProduct S.X₁ :=
  (KernelFork.IsLimit.lift' (sequentialProduct_shortExact S hS).fIsKernel
    (sequentialRoosPrimitiveLift S ≫ sequentialDifference S.X₂)
    (sequentialRoosPrimitiveLift_closed S)).1

@[reassoc]
theorem sequentialRoosPrimitiveCoefficient_f (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) :
    sequentialRoosPrimitiveCoefficient S hS ≫ sequentialProductMap S.f =
      sequentialRoosPrimitiveLift S ≫ sequentialDifference S.X₂ :=
  (KernelFork.IsLimit.lift' (sequentialProduct_shortExact S hS).fIsKernel
    (sequentialRoosPrimitiveLift S ≫ sequentialDifference S.X₂)
    (sequentialRoosPrimitiveLift_closed S)).2

/-- The original positive connecting reader holds on the earned cover. -/
@[reassoc]
theorem sequentialRoosPrimitiveCover_connecting (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) :
    sequentialRoosPrimitiveCover S ≫ sequentialRoosConnecting S hS =
      sequentialRoosPrimitiveCoefficient S hS ≫ sequentialLimOneπ S.X₁ :=
  sequentialRoosConnecting_eq S hS (sequentialRoosPrimitiveCover S)
    (sequentialRoosPrimitiveLift S) (sequentialRoosPrimitiveCoefficient S hS)
    (sequentialRoosPrimitiveLift_g S) (sequentialRoosPrimitiveCoefficient_f S hS)

variable {S T : ShortComplex (ℕᵒᵖ ⥤ C)}

/-- Arbitrary original coefficients give the canonical map between these native pullbacks. -/
def sequentialRoosPrimitiveMap (μ : S ⟶ T) :
    sequentialRoosPrimitiveObject S ⟶ sequentialRoosPrimitiveObject T :=
  pullback.lift (sequentialRoosPrimitiveLift S ≫ sequentialProductMap μ.τ₂)
    (sequentialRoosPrimitiveCover S ≫ limMap μ.τ₃) (by
      have h := (sequentialProductRowMap μ).comm₂₃
      change sequentialProductMap μ.τ₂ ≫ sequentialProductMap T.g =
        sequentialProductMap S.g ≫ sequentialProductMap μ.τ₃ at h
      calc
        _ = sequentialRoosPrimitiveLift S ≫
            (sequentialProductMap S.g ≫ sequentialProductMap μ.τ₃) := by
          rw [Category.assoc, h]
        _ = (sequentialRoosPrimitiveCover S ≫ sequentialLimitToProduct S.X₃) ≫
            sequentialProductMap μ.τ₃ := by
          rw [← Category.assoc, sequentialRoosPrimitiveLift_g]
        _ = _ := by
          rw [Category.assoc, sequentialLimitToProduct_naturality, ← Category.assoc])

@[reassoc]
theorem sequentialRoosPrimitiveMap_lift (μ : S ⟶ T) :
    sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveLift T =
      sequentialRoosPrimitiveLift S ≫ sequentialProductMap μ.τ₂ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem sequentialRoosPrimitiveMap_cover (μ : S ⟶ T) :
    sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveCover T =
      sequentialRoosPrimitiveCover S ≫ limMap μ.τ₃ :=
  pullback.lift_snd _ _ _

/-- The original kernel coefficient is natural on the actual common-cover maps. -/
@[reassoc]
theorem sequentialRoosPrimitiveMap_coefficient (μ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveCoefficient T hT =
      sequentialRoosPrimitiveCoefficient S hS ≫ sequentialProductMap μ.τ₁ := by
  haveI : Mono (sequentialProductMap T.f) := (sequentialProduct_shortExact T hT).mono_f
  have h := (sequentialProductRowMap μ).comm₁₂
  change sequentialProductMap μ.τ₁ ≫ sequentialProductMap T.f =
    sequentialProductMap S.f ≫ sequentialProductMap μ.τ₂ at h
  apply (cancel_mono (sequentialProductMap T.f)).1
  calc
    (sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveCoefficient T hT) ≫
        sequentialProductMap T.f =
      sequentialRoosPrimitiveMap μ ≫ sequentialRoosPrimitiveLift T ≫
        sequentialDifference T.X₂ := by
      rw [Category.assoc, sequentialRoosPrimitiveCoefficient_f]
    _ = sequentialRoosPrimitiveLift S ≫ sequentialProductMap μ.τ₂ ≫
        sequentialDifference T.X₂ := by
      rw [← Category.assoc, sequentialRoosPrimitiveMap_lift, Category.assoc]
    _ = sequentialRoosPrimitiveLift S ≫ sequentialDifference S.X₂ ≫
        sequentialProductMap μ.τ₂ := by rw [sequentialDifference_naturality]
    _ = sequentialRoosPrimitiveCoefficient S hS ≫ sequentialProductMap S.f ≫
        sequentialProductMap μ.τ₂ := by
      rw [← Category.assoc, ← sequentialRoosPrimitiveCoefficient_f, Category.assoc]
    _ = (sequentialRoosPrimitiveCoefficient S hS ≫ sequentialProductMap μ.τ₁) ≫
        sequentialProductMap T.f := by rw [← h, ← Category.assoc]

end CategoryTheory.Limits
