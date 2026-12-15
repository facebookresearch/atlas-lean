/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorCommonModel

/-!
# Constant original cochain models with arbitrary coefficients

A constant cochain tower has its original complex as a limiting point
and identity bonding sections. The common-model coefficient construction
therefore gives a canonical Milnor sequence whose middle term is the
homology of the actual coefficient image of that original complex.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe uC vC uD vD
variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
  (K : CochainComplex C ℤ)

/-- The original complex defines its literal constant inverse tower. -/
abbrev sequentialCochainConstantTower : ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  (Functor.const ℕᵒᵖ).obj K

/-- The original complex, with its identity legs, is the constant cone point. -/
def sequentialCochainConstantCone : Cone (sequentialCochainConstantTower K) :=
  Cone.mk K (𝟙 (sequentialCochainConstantTower K))

/-- Original maps to level zero prove the actual constant cone's universal property. -/
def sequentialCochainConstantConeIsLimit : IsLimit (sequentialCochainConstantCone K) where
  lift c := c.π.app (op 0)
  fac c j := by
    rcases j with ⟨k⟩
    simpa only [sequentialCochainConstantCone, sequentialCochainConstantTower,
      Functor.const_obj_map, NatTrans.id_app, Category.comp_id, Category.id_comp] using
      (c.w (homOfLE (Nat.zero_le k)).op).symm
  uniq c m hm := by
    simpa only [sequentialCochainConstantCone, NatTrans.id_app, Category.comp_id] using hm (op 0)

local instance constantCoefficientLimit : HasLimit (sequentialCochainConstantTower K) :=
  HasLimit.mk ⟨sequentialCochainConstantCone K, sequentialCochainConstantConeIsLimit K⟩

/-- Identity sections belong to the actual original constant bonding maps. -/
def sequentialCochainConstantSection (k : ℕ) (i : ℤ) :
    ((sequentialCochainConstantTower K).obj (op k)).X i ⟶
      ((sequentialCochainConstantTower K).obj (op (k+1))).X i := 𝟙 _

/-- The original identity sections satisfy the same literal bonding identities. -/
theorem sequentialCochainConstantSection_right_inverse (k : ℕ) (i : ℤ) :
    sequentialCochainConstantSection K k i ≫
        ((sequentialCochainConstantTower K).map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _ := by
  simp only [sequentialCochainConstantSection, sequentialCochainConstantTower,
    Functor.const_obj_map, HomologicalComplex.id_f, Category.id_comp]

/-- The actual canonical coefficient sequence on the original constant complex. -/
abbrev sequentialCochainMilnorConstantCoefficient (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesLimitsOfShape (Discrete ℕ) F] (n : ℤ) : ShortComplex D :=
  sequentialCochainMilnorCommonCoefficient (sequentialCochainConstantTower K)
    (sequentialCochainConstantCone K) (sequentialCochainConstantConeIsLimit K)
    (sequentialCochainConstantSection K) (sequentialCochainConstantSection_right_inverse K) F n

/-- The original constant tower gives a genuine modeled short exact Milnor sequence. -/
theorem sequentialCochainMilnorConstantCoefficient_shortExact
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesLimitsOfShape (Discrete ℕ) F] (n : ℤ) :
    (sequentialCochainMilnorConstantCoefficient K F n).ShortExact :=
  sequentialCochainMilnorCommonCoefficient_shortExact _ _ _ _ _ _ _

/-- Arbitrary original coefficient transformations act on the actual constant-model sequence. -/
def sequentialCochainMilnorConstantCoefficientMap
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesLimitsOfShape (Discrete ℕ) F] [PreservesLimitsOfShape (Discrete ℕ) G]
    (α : F ⟶ G) (n : ℤ) :
    sequentialCochainMilnorConstantCoefficient K F n ⟶
      sequentialCochainMilnorConstantCoefficient K G n :=
  sequentialCochainMilnorCommonCoefficientMap _ _ _ _ _ α n

/-- The middle map is homology of the original coefficient component at the original complex. -/
@[simp]
theorem sequentialCochainMilnorConstantCoefficientMap_τ₂
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesLimitsOfShape (Discrete ℕ) F] [PreservesLimitsOfShape (Discrete ℕ) G]
    (α : F ⟶ G) (n : ℤ) :
    (sequentialCochainMilnorConstantCoefficientMap K α n).τ₂ =
      homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K) n :=
  sequentialCochainMilnorCommonCoefficientMap_τ₂ _ _ _ _ _ _ _

end HomologicalComplex
