/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorExactTransport

/-!
# Coefficient naturality of exact Milnor transport

The native homology and limit coefficient squares determine the two
right components of exact Milnor transport. Uniqueness of the kernel
comparison then proves the entire sequence square, including the original
raw lim-one term. No compatibility of chosen representatives is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe uC vC uD vD
variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfShape (Discrete ℕ) F] [PreservesLimitsOfShape (Discrete ℕ) G]
  (α : F ⟶ G) (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]

local instance exactNaturalityCochainLimits : HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ) :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

local instance exactNaturalitySourceLimits : HasLimitsOfShape ℕᵒᵖ C :=
  ⟨fun A => hasLimit_of_sequential_product_and_kernel A⟩

local instance exactNaturalityTargetLimits : HasLimitsOfShape ℕᵒᵖ D :=
  ⟨fun A => hasLimit_of_sequential_product_and_kernel A⟩

/-- The original exact middle comparison preserves the original coefficient transformation. -/
@[reassoc]
theorem sequentialCochainMilnorExactMiddleIso_coefficient (n : ℤ) :
    α.app ((limit T).homology n) ≫ (sequentialCochainMilnorExactMiddleIso G T n).hom =
      (sequentialCochainMilnorExactMiddleIso F T n).hom ≫
        homologyMap (limMap (sequentialCochainCoefficientTowerMap T α)) n := by
  change α.app ((limit T).homology n) ≫
      (sequentialCochainExactHomologyIso G (limit T) n).inv ≫
        homologyMap (sequentialCochainExactLimitIso G T).hom n =
    ((sequentialCochainExactHomologyIso F (limit T) n).inv ≫
      homologyMap (sequentialCochainExactLimitIso F T).hom n) ≫ _
  rw [← Category.assoc, sequentialCochainExactHomologyIso_inv_coefficient,
    Category.assoc, ← homologyMap_comp, sequentialCochainExactLimitIso_coefficient,
    homologyMap_comp, ← Category.assoc]

/-- The original exact right comparison preserves all coefficient maps on homology limits. -/
@[reassoc]
theorem sequentialCochainMilnorExactRightIso_coefficient (n : ℤ) :
    α.app (limit (sequentialCochainHomologyTower T n)) ≫
        (sequentialCochainMilnorExactRightIso G T n).hom =
      (sequentialCochainMilnorExactRightIso F T n).hom ≫
        limMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T α)
          (homologyFunctor D (ComplexShape.up ℤ) n)) := by
  apply limit.hom_ext
  rintro ⟨k⟩
  simp only [Category.assoc, sequentialCochainMilnorExactRightIso_hom_π,
    sequentialCochainMilnorExactRightIso_hom_π_assoc,
    limMap_π, Functor.whiskerRight_app]
  calc
    _ = F.map (limit.π (sequentialCochainHomologyTower T n) (op k)) ≫
        α.app ((T.obj (op k)).homology n) ≫
        (sequentialCochainExactHomologyIso G (T.obj (op k)) n).inv := by
      rw [← Category.assoc, ← α.naturality, Category.assoc]
    _ = _ := by
      rw [sequentialCochainExactHomologyIso_inv_coefficient]
      simp only [Category.assoc]

variable
  (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
  (hs : ∀ k : ℕ, ∀ i : ℤ,
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

/-- The original coefficient transformation on the original short complex. -/
abbrev sequentialCochainMilnorOriginalCoefficientMap (n : ℤ) :
    (sequentialCochainMilnor T s hs n).map F ⟶
      (sequentialCochainMilnor T s hs n).map G :=
  (sequentialCochainMilnor T s hs n).mapNatTrans α

/-- The complete exact-transport square is forced by the two earned original right squares. -/
theorem sequentialCochainMilnorExactTransportIso_coefficient (n : ℤ) :
    sequentialCochainMilnorOriginalCoefficientMap α T s hs n ≫
        (sequentialCochainMilnorExactTransportIso G T s hs n).hom =
      (sequentialCochainMilnorExactTransportIso F T s hs n).hom ≫
        sequentialCochainMilnorCoefficientMap T s hs α n := by
  apply ShortComplex.rightDeterminedMap_square
    (sequentialCochainCoefficientMilnor_shortExact T s hs F n)
    (sequentialCochainCoefficientMilnor_shortExact T s hs G n)
  · exact sequentialCochainMilnorExactMiddleIso_coefficient α T n
  · exact sequentialCochainMilnorExactRightIso_coefficient α T n

/-- The raw derived-limit component of exact transport preserves original coefficient maps. -/
@[reassoc]
theorem sequentialCochainMilnorExactTransportIso_left_coefficient (n : ℤ) :
    α.app (sequentialLimOne (sequentialCochainHomologyTower T (n-1))) ≫
        (sequentialCochainMilnorExactTransportIso G T s hs n).hom.τ₁ =
      (sequentialCochainMilnorExactTransportIso F T s hs n).hom.τ₁ ≫
        sequentialLimOneMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T α)
          (homologyFunctor D (ComplexShape.up ℤ) (n-1))) := by
  exact congrArg ShortComplex.Hom.τ₁
    (sequentialCochainMilnorExactTransportIso_coefficient α T s hs n)

end HomologicalComplex
