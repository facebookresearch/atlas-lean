/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainExactCoefficient
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorCoefficient
public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModelNaturality

/-!
# Canonical Milnor coefficients on a common original limit model

Countable-product and finite-limit preservation make the image of an
original limiting cone a limiting cone of the mapped cochain tower.
Coefficient transformations consequently act on the same original point.
The universal original-model map is exactly their component on that
point, and the modeled Milnor sequence preserves the original cone legs.
No model isomorphism or compatibility of bonding sections is supplied.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe uC vC uD vD
variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
  (c : Cone T) (hc : IsLimit c)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesLimitsOfShape (Discrete ℕ) F]

local instance commonModelLimits : HasLimitsOfShape ℕᵒᵖ D :=
  ⟨fun A => hasLimit_of_sequential_product_and_kernel A⟩

local instance commonModelCochainLimits : HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ) :=
  ⟨fun A => hasLimit_of_sequential_product_and_kernel A⟩

local instance commonModelFiniteLimits :
    PreservesFiniteLimits (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  sequentialCochainCoefficient_preservesFiniteLimits F

local instance commonModelProducts :
    PreservesLimitsOfShape (Discrete ℕ) (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  sequentialCochainCoefficient_preservesLimitsOfShape F

/-- The original cone is mapped by the original degreewise coefficient functor. -/
abbrev sequentialCochainCommonCoefficientCone : Cone (sequentialCochainCoefficientTower T F) :=
  (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapCone c

/-- The mapped cone is limiting by the earned product-and-kernel preservation theorem. -/
def sequentialCochainCommonCoefficientConeIsLimit :
    IsLimit (sequentialCochainCommonCoefficientCone T c F) := by
  haveI : PreservesLimit T (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    sequentialLimitExactCoefficient_preserves _ T
  exact isLimitOfPreserves _ hc

variable {F}
  {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]
  [PreservesLimitsOfShape (Discrete ℕ) G]

/-- On a common original model, the universal coefficient map is the original point component. -/
theorem sequentialCochainCommonCoefficientLimitMap (α : F ⟶ G) :
    sequentialCochainOriginalLimitMap (sequentialCochainCoefficientTowerMap T α)
        (sequentialCochainCommonCoefficientCone T c F)
        (sequentialCochainCommonCoefficientCone T c G)
        (sequentialCochainCommonCoefficientConeIsLimit T c hc G) =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app c.pt := by
  apply (sequentialCochainCommonCoefficientConeIsLimit T c hc G).hom_ext
  rintro ⟨k⟩
  rw [sequentialCochainOriginalLimitMap_π]
  change (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (c.π.app (op k)) ≫
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app (T.obj (op k)) =
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app c.pt ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (c.π.app (op k))
  exact NatTrans.mapHomologicalComplex_naturality α (c.π.app (op k))

variable
  (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
  (hs : ∀ k : ℕ, ∀ i : ℤ,
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

/-- The canonical Milnor sequence on the image of the common original limiting point. -/
abbrev sequentialCochainMilnorCommonCoefficient (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesLimitsOfShape (Discrete ℕ) F] (n : ℤ) : ShortComplex D :=
  sequentialCochainMilnorOriginal (sequentialCochainCoefficientTower T F)
    (sequentialCochainCoefficientSection T F s)
    (sequentialCochainCoefficientSection_right_inverse T F s hs)
    (sequentialCochainCommonCoefficientCone T c F)
    (sequentialCochainCommonCoefficientConeIsLimit T c hc F) n

/-- Mapped original sections earn the modeled coefficient short exact sequence. -/
theorem sequentialCochainMilnorCommonCoefficient_shortExact
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesLimitsOfShape (Discrete ℕ) F] (n : ℤ) :
    (sequentialCochainMilnorCommonCoefficient T c hc s hs F n).ShortExact :=
  sequentialCochainMilnorOriginal_shortExact _ _ _ _ _ _

/-- The original coefficient transformation gives the modeled Milnor map. -/
def sequentialCochainMilnorCommonCoefficientMap (α : F ⟶ G) (n : ℤ) :
    sequentialCochainMilnorCommonCoefficient T c hc s hs F n ⟶
      sequentialCochainMilnorCommonCoefficient T c hc s hs G n :=
  sequentialCochainMilnorOriginalMap
    (sequentialCochainCoefficientTowerMap T α)
    (sequentialCochainCommonCoefficientCone T c F)
    (sequentialCochainCommonCoefficientConeIsLimit T c hc F)
    (sequentialCochainCommonCoefficientCone T c G)
    (sequentialCochainCommonCoefficientConeIsLimit T c hc G)
    (sequentialCochainCoefficientSection T F s)
    (sequentialCochainCoefficientSection_right_inverse T F s hs)
    (sequentialCochainCoefficientSection T G s)
    (sequentialCochainCoefficientSection_right_inverse T G s hs) n

/-- The middle coefficient map is homology of the original transformation at the common point. -/
@[simp]
theorem sequentialCochainMilnorCommonCoefficientMap_τ₂ (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).τ₂ =
      homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app c.pt) n := by
  change homologyMap (sequentialCochainOriginalLimitMap _ _ _ _) n = _
  rw [sequentialCochainCommonCoefficientLimitMap]

/-- The left coefficient component remains the original raw lim-one map of mapped homology towers. -/
@[simp]
theorem sequentialCochainMilnorCommonCoefficientMap_τ₁ (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).τ₁ =
      sequentialLimOneMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T α)
        (homologyFunctor D (ComplexShape.up ℤ) (n-1))) := rfl

/-- The right coefficient component remains the actual limit map of the mapped homology towers. -/
@[simp]
theorem sequentialCochainMilnorCommonCoefficientMap_τ₃ (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).τ₃ =
      limMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T α)
        (homologyFunctor D (ComplexShape.up ℤ) n)) := rfl

/-- The modeled canonical projection retains each original mapped cone leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorCommonCoefficient_g_π (n : ℤ) (k : ℕ) :
    (sequentialCochainMilnorCommonCoefficient T c hc s hs F n).g ≫
        limit.π (sequentialCochainHomologyTower (sequentialCochainCoefficientTower T F) n) (op k) =
      homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (c.π.app (op k))) n :=
  sequentialCochainMilnorOriginal_g_π _ _ _ _ _ _ _

/-- The canonical left modeled arrow preserves the actual common-point coefficient map. -/
@[reassoc]
theorem sequentialCochainMilnorCommonCoefficientMap_left (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).τ₁ ≫
        (sequentialCochainMilnorCommonCoefficient T c hc s hs G n).f =
      (sequentialCochainMilnorCommonCoefficient T c hc s hs F n).f ≫
        homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app c.pt) n := by
  simpa only [sequentialCochainMilnorCommonCoefficientMap_τ₂] using
    (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).comm₁₂

/-- The canonical right modeled arrow preserves the actual common-point coefficient map. -/
@[reassoc]
theorem sequentialCochainMilnorCommonCoefficientMap_right (α : F ⟶ G) (n : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app c.pt) n ≫
        (sequentialCochainMilnorCommonCoefficient T c hc s hs G n).g =
      (sequentialCochainMilnorCommonCoefficient T c hc s hs F n).g ≫
        (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).τ₃ := by
  simpa only [sequentialCochainMilnorCommonCoefficientMap_τ₂] using
    (sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n).comm₂₃

/-- The original common-model coefficient map preserves the identity coefficient transformation. -/
@[simp]
theorem sequentialCochainMilnorCommonCoefficientMap_id (n : ℤ) :
    sequentialCochainMilnorCommonCoefficientMap T c hc s hs (𝟙 F) n = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · simp [sequentialCochainMilnorCommonCoefficientMap_τ₁]
  · simp [sequentialCochainMilnorCommonCoefficientMap_τ₂]
  · simp [sequentialCochainMilnorCommonCoefficientMap_τ₃]

/-- Original common-model maps compose under successive coefficient transformations. -/
theorem sequentialCochainMilnorCommonCoefficientMap_comp
    {H : C ⥤ D} [H.Additive] [PreservesFiniteLimits H]
    [PreservesLimitsOfShape (Discrete ℕ) H] (α : F ⟶ G) (β : G ⟶ H) (n : ℤ) :
    sequentialCochainMilnorCommonCoefficientMap T c hc s hs (α ≫ β) n =
      sequentialCochainMilnorCommonCoefficientMap T c hc s hs α n ≫
        sequentialCochainMilnorCommonCoefficientMap T c hc s hs β n := by
  apply ShortComplex.hom_ext
  · simp only [sequentialCochainMilnorCommonCoefficientMap_τ₁, ShortComplex.comp_τ₁,
      sequentialCochainCoefficientTowerMap_comp, Functor.whiskerRight_comp,
      sequentialLimOneMap_comp]
  · simp only [sequentialCochainMilnorCommonCoefficientMap_τ₂, ShortComplex.comp_τ₂,
      NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, homologyMap_comp]
  · simp only [sequentialCochainMilnorCommonCoefficientMap_τ₃, ShortComplex.comp_τ₃,
      sequentialCochainCoefficientTowerMap_comp, Functor.whiskerRight_comp, ← lim.map_comp]

end HomologicalComplex
