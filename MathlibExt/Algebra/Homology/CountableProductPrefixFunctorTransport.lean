/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Functor transport of the specified product-prefix limit

A functor between categories of complexes that preserves the specified
prefix-diagram limit transports its original limiting cone. The native
preservation isomorphism, composed with the actual original limit chart,
identifies the functor's image of the original complex with the limit of
the functor's images of those same prefixes.

Compatible original complex maps and prefix-diagram maps commute with this
comparison. Natural transformations between two such functors satisfy the
same original projection square. Preservation is required only for the
displayed diagrams.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI uI'

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {I : Type uI} {c : ComplexShape I} {I' : Type uI'} {c' : ComplexShape I'}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (H : HomologicalComplex C c ⥤ HomologicalComplex D c')
  [PreservesLimit (countableProductPrefixFunctor K X χ b a hrow) H]

local notation "F" => countableProductPrefixFunctor K X χ b a hrow
local notation "p" z => countableProductPrefixProjection K X χ b a hrow (z : ℤ).toNat
local notation "e" => countableProductPrefixLimitIso K X χ b a hrow

/-- Native preservation transports the actual original limiting cone. -/
def countableProductPrefixFunctorMapConeIsLimit :
    IsLimit (H.mapCone (countableProductPrefixCone K X χ b a hrow)) :=
  isLimitOfPreserves H (countableProductPrefixConeIsLimit K X χ b a hrow)

/-- The actual original chart and native preservation give the computed comparison. -/
def countableProductPrefixFunctorLimitIso : H.obj K ≅ limit (F ⋙ H) :=
  H.mapIso e.symm ≪≫ preservesLimitIso H F

/-- The comparison retains the functor image of each original cochain prefix map. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixFunctorLimitIso_hom_projection (z : OrderDual ℤ) :
    (countableProductPrefixFunctorLimitIso K X χ b a hrow H).hom ≫ limit.π (F ⋙ H) z =
      H.map (p z) := by
  simp only [countableProductPrefixFunctorLimitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, preservesLimitIso_hom_π, ← H.map_comp,
    countableProductPrefixLimitIso_inv_projection]

/-- The inverse comparison recovers the same original mapped prefix projections. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixFunctorLimitIso_inv_projection (z : OrderDual ℤ) :
    (countableProductPrefixFunctorLimitIso K X χ b a hrow H).inv ≫ H.map (p z) =
      limit.π (F ⋙ H) z := by
  simp only [countableProductPrefixFunctorLimitIso, Iso.trans_inv, Functor.mapIso_inv,
    Iso.symm_inv, Category.assoc, ← H.map_comp,
    countableProductPrefixLimitIso_hom_projection, preservesLimitIso_inv_π]

/-- The transported cone lift is the actual image of the original cochain lift. -/
theorem countableProductPrefixFunctorMapCone_lift (t : Cone F) :
    (countableProductPrefixFunctorMapConeIsLimit K X χ b a hrow H).lift (H.mapCone t) =
      H.map ((countableProductPrefixConeIsLimit K X χ b a hrow).lift t) :=
  preserves_lift_mapCone H F (countableProductPrefixCone K X χ b a hrow) t
    (countableProductPrefixConeIsLimit K X χ b a hrow)

section OriginalMaps

variable (L : HomologicalComplex C c) (Y : I → ℕ → C)
  [∀ i, HasProduct (Y i)] (ψ : ∀ i, L.X i ≅ ∏ᶜ Y i)
  (b' : ∀ i j n, Y i n ⟶ Y j n)
  (a' : ∀ i j n, (k : Fin n) → Y i k.val ⟶ Y j n)
  (hrow' : ∀ i j n, L.d i j ≫ (ψ j).hom ≫ Pi.π (Y j) n =
    (ψ i).hom ≫ (Pi.π (Y i) n ≫ b' i j n +
      ∑ k : Fin n, Pi.π (Y i) k.val ≫ a' i j n k))
  [PreservesLimit (countableProductPrefixFunctor L Y ψ b' a' hrow') H]

local notation "G" => countableProductPrefixFunctor L Y ψ b' a' hrow'
local notation "q" z => countableProductPrefixProjection L Y ψ b' a' hrow' (z : ℤ).toNat
local notation "EH" => countableProductPrefixFunctorLimitIso K X χ b a hrow H
local notation "E'H" => countableProductPrefixFunctorLimitIso L Y ψ b' a' hrow' H

/-- A compatible original complex map and prefix-diagram map retain the transported chart. -/
@[reassoc]
theorem countableProductPrefixFunctorLimitIso_naturality (f : K ⟶ L) (α : F ⟶ G)
    (w : ∀ z : OrderDual ℤ, f ≫ q z = p z ≫ α.app z) :
    H.map f ≫ E'H.hom = EH.hom ≫ limMap (Functor.whiskerRight α H) := by
  apply limit.hom_ext
  intro z
  simp only [Category.assoc, countableProductPrefixFunctorLimitIso_hom_projection,
    countableProductPrefixFunctorLimitIso_hom_projection_assoc,
    limMap_π, Functor.whiskerRight_app]
  rw [← H.map_comp, ← H.map_comp, w z]

/-- The inverse comparison has the same original compatible-map naturality. -/
theorem countableProductPrefixFunctorLimitIso_inv_naturality (f : K ⟶ L) (α : F ⟶ G)
    (w : ∀ z : OrderDual ℤ, f ≫ q z = p z ≫ α.app z) :
    limMap (Functor.whiskerRight α H) ≫ E'H.inv = EH.inv ≫ H.map f := by
  have h := congrArg (fun g => EH.inv ≫ g ≫ E'H.inv)
    (countableProductPrefixFunctorLimitIso_naturality K X χ b a hrow H
      L Y ψ b' a' hrow' f α w)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

end OriginalMaps

section TargetTransformations

variable (J : HomologicalComplex C c ⥤ HomologicalComplex D c') [PreservesLimit F J]

/-- Arbitrary target transformations commute with the actual mapped-prefix limit charts. -/
theorem countableProductPrefixFunctorLimitIso_target_naturality (τ : H ⟶ J) :
    τ.app K ≫ (countableProductPrefixFunctorLimitIso K X χ b a hrow J).hom =
      (countableProductPrefixFunctorLimitIso K X χ b a hrow H).hom ≫
        limMap (Functor.whiskerLeft F τ) := by
  apply limit.hom_ext
  intro z
  simp only [Category.assoc, countableProductPrefixFunctorLimitIso_hom_projection,
    countableProductPrefixFunctorLimitIso_hom_projection_assoc,
    limMap_π, Functor.whiskerLeft_app]
  exact (τ.naturality (p z)).symm

end TargetTransformations

end HomologicalComplex
