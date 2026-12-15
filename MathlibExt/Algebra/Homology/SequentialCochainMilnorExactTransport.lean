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
public import MathlibExt.Algebra.Homology.ShortComplex.RightDeterminedMap

/-!
# Exact transport of canonical sequential cochain Milnor sequences

An additive functor preserving finite limits, finite colimits and
countable products gives native isomorphisms on the middle and right
terms of the canonical Milnor sequence. Their original projection laws
prove the right square. Native kernel universality then gives the unique
left comparison and an actual isomorphism of short exact sequences.

The left comparison is specified by its canonical Milnor inclusion.
The construction does not supply a connecting-map compatibility or an
isomorphism of derived-limit objects as an assumption.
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
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfShape (Discrete ℕ) F]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
  (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
  (hs : ∀ k : ℕ, ∀ i : ℤ,
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

local instance milnorExactTransportLimits : HasLimitsOfShape ℕᵒᵖ C :=
  ⟨fun A => hasLimit_of_sequential_product_and_kernel A⟩

local instance milnorExactTransportMappedLimits : HasLimitsOfShape ℕᵒᵖ D :=
  ⟨fun A => hasLimit_of_sequential_product_and_kernel A⟩

local instance milnorExactTransportMappedCochainLimit :
    HasLimit (sequentialCochainCoefficientTower T F) :=
  hasLimit_of_sequential_product_and_kernel _

/-- The native cochain limit and homology comparisons give the actual middle comparison. -/
def sequentialCochainMilnorExactMiddleIso (n : ℤ) :
    F.obj ((limit T).homology n) ≅
      (limit (sequentialCochainCoefficientTower T F)).homology n :=
  (sequentialCochainExactHomologyIso F (limit T) n).symm ≪≫
    (homologyFunctor D (ComplexShape.up ℤ) n).mapIso
      (sequentialCochainExactLimitIso F T)

/-- The middle comparison retains each actual mapped original homology projection. -/
@[reassoc]
theorem sequentialCochainMilnorExactMiddleIso_hom_π (n : ℤ) (k : ℕ) :
    (sequentialCochainMilnorExactMiddleIso F T n).hom ≫
        homologyMap (limit.π (sequentialCochainCoefficientTower T F) (op k)) n =
      F.map (homologyMap (limit.π T (op k)) n) ≫
        (sequentialCochainExactHomologyIso F (T.obj (op k)) n).inv := by
  change ((sequentialCochainExactHomologyIso F (limit T) n).inv ≫
      homologyMap (sequentialCochainExactLimitIso F T).hom n) ≫ _ = _
  rw [Category.assoc, ← homologyMap_comp, sequentialCochainExactLimitIso_hom_π,
    ← sequentialCochainExactHomologyIso_inv_naturality]

/-- The native homology-tower and limit comparisons give the actual right comparison. -/
def sequentialCochainMilnorExactRightIso (n : ℤ) :
    F.obj (limit (sequentialCochainHomologyTower T n)) ≅
      limit (sequentialCochainHomologyTower (sequentialCochainCoefficientTower T F) n) :=
  sequentialLimitExactCoefficientIso F (sequentialCochainHomologyTower T n) ≪≫
    lim.mapIso (sequentialCochainExactHomologyTowerIso F T n).symm

/-- The right comparison reads every original mapped homology-limit projection. -/
@[reassoc]
theorem sequentialCochainMilnorExactRightIso_hom_π (n : ℤ) (k : ℕ) :
    (sequentialCochainMilnorExactRightIso F T n).hom ≫
        limit.π (sequentialCochainHomologyTower
          (sequentialCochainCoefficientTower T F) n) (op k) =
      F.map (limit.π (sequentialCochainHomologyTower T n) (op k)) ≫
        (sequentialCochainExactHomologyIso F (T.obj (op k)) n).inv := by
  change ((sequentialLimitExactCoefficientIso F (sequentialCochainHomologyTower T n)).hom ≫
      limMap (sequentialCochainExactHomologyTowerIso F T n).inv) ≫ _ = _
  rw [Category.assoc, limMap_π, ← Category.assoc, sequentialLimitExactCoefficientIso_hom_π]

/-- Original projection equations prove the right square of exact Milnor transport. -/
theorem sequentialCochainMilnorExact_right_square (n : ℤ) :
    (sequentialCochainMilnorExactMiddleIso F T n).hom ≫
        (sequentialCochainCoefficientMilnor T s hs F n).g =
      F.map (sequentialCochainMilnor T s hs n).g ≫
        (sequentialCochainMilnorExactRightIso F T n).hom := by
  apply limit.hom_ext
  rintro ⟨k⟩
  rw [Category.assoc, sequentialCochainMilnor_g_π,
    sequentialCochainMilnorExactMiddleIso_hom_π, Category.assoc,
    sequentialCochainMilnorExactRightIso_hom_π, ← Category.assoc,
    ← F.map_comp, sequentialCochainMilnor_g_π]

/-- Exactness of the coefficient functor preserves the original canonical short exact sequence. -/
theorem sequentialCochainMilnorExact_mapped_shortExact (n : ℤ) :
    ((sequentialCochainMilnor T s hs n).map F).ShortExact :=
  (sequentialCochainMilnor_shortExact T s hs n).map_of_exact F

/-- The two computed right comparisons earn the complete canonical Milnor sequence isomorphism. -/
def sequentialCochainMilnorExactTransportIso (n : ℤ) :
    (sequentialCochainMilnor T s hs n).map F ≅
      sequentialCochainCoefficientMilnor T s hs F n :=
  ShortComplex.rightDeterminedIso
    (sequentialCochainMilnorExact_mapped_shortExact F T s hs n)
    (sequentialCochainCoefficientMilnor_shortExact T s hs F n)
    (sequentialCochainMilnorExactMiddleIso F T n)
    (sequentialCochainMilnorExactRightIso F T n)
    (sequentialCochainMilnorExact_right_square F T s hs n)

/-- The middle term of exact transport is the original native limit and homology comparison. -/
@[simp]
theorem sequentialCochainMilnorExactTransportIso_hom_τ₂ (n : ℤ) :
    (sequentialCochainMilnorExactTransportIso F T s hs n).hom.τ₂ =
      (sequentialCochainMilnorExactMiddleIso F T n).hom := rfl

/-- The right term of exact transport is the original native homology-limit comparison. -/
@[simp]
theorem sequentialCochainMilnorExactTransportIso_hom_τ₃ (n : ℤ) :
    (sequentialCochainMilnorExactTransportIso F T s hs n).hom.τ₃ =
      (sequentialCochainMilnorExactRightIso F T n).hom := rfl

/-- The left term is characterized by the original canonical Milnor inclusion. -/
@[reassoc]
theorem sequentialCochainMilnorExactTransportIso_left (n : ℤ) :
    (sequentialCochainMilnorExactTransportIso F T s hs n).hom.τ₁ ≫
        (sequentialCochainCoefficientMilnor T s hs F n).f =
      F.map (sequentialCochainMilnor T s hs n).f ≫
        (sequentialCochainMilnorExactMiddleIso F T n).hom :=
  (sequentialCochainMilnorExactTransportIso F T s hs n).hom.comm₁₂

/-- Any comparison with the same original middle and right terms is the constructed comparison. -/
theorem sequentialCochainMilnorExactTransportIso_unique (n : ℤ)
    (φ : (sequentialCochainMilnor T s hs n).map F ⟶
      sequentialCochainCoefficientMilnor T s hs F n)
    (h₂ : φ.τ₂ = (sequentialCochainMilnorExactMiddleIso F T n).hom)
    (h₃ : φ.τ₃ = (sequentialCochainMilnorExactRightIso F T n).hom) :
    φ = (sequentialCochainMilnorExactTransportIso F T s hs n).hom := by
  rw [← ShortComplex.rightDeterminedMap_unique
    (sequentialCochainCoefficientMilnor_shortExact T s hs F n) φ, h₂, h₃]
  rfl

end HomologicalComplex
