/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.TargetTransportMixedNaturality
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Short-complex rows of mixed derived coefficients

Two composable mixed coefficient maps form a derived short complex
whenever their original postcomposition maps have zero composite.
The three canonical endpoint comparisons give its natural short-complex
isomorphism to the postcomposition row. Exactness and short exactness
are transported by this constructed isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F₀ F₁ F₂ : C ⥤ D) [F₀.Additive] [F₁.Additive] [F₂.Additive]
  (U₀ U₁ U₂ : D ⥤ E) [U₀.Additive] [U₁.Additive] [U₂.Additive]
  [U₀.PreservesHomology] [U₁.PreservesHomology] [U₂.PreservesHomology]
  (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) (τ : U₀ ⟶ U₁) (σ : U₁ ⟶ U₂) (n : ℕ)
  (w : (whiskerRight (NatTrans.rightDerived α n) U₀ ≫
      whiskerLeft (F₁.rightDerived n) τ) ≫
    (whiskerRight (NatTrans.rightDerived β n) U₁ ≫
      whiskerLeft (F₂.rightDerived n) σ) = 0)

include w in
/-- The original zero composite is retained by the mixed derived maps. -/
theorem rightDerivedMixedRow_zero :
    NatTrans.rightDerived (whiskerRight α U₀ ≫ whiskerLeft F₁ τ) n ≫
      NatTrans.rightDerived (whiskerRight β U₁ ≫ whiskerLeft F₂ σ) n = 0 := by
  let d₀ := NatTrans.rightDerived (whiskerRight α U₀ ≫ whiskerLeft F₁ τ) n
  let d₁ := NatTrans.rightDerived (whiskerRight β U₁ ≫ whiskerLeft F₂ σ) n
  let a := whiskerRight (NatTrans.rightDerived α n) U₀ ≫
    whiskerLeft (F₁.rightDerived n) τ
  let b := whiskerRight (NatTrans.rightDerived β n) U₁ ≫
    whiskerLeft (F₂.rightDerived n) σ
  let e₀ := (F₀.rightDerivedCompIso U₀ n).hom
  let e₁ := (F₁.rightDerivedCompIso U₁ n).hom
  let e₂ := (F₂.rightDerivedCompIso U₂ n).hom
  have h₀ : d₀ ≫ e₁ = e₀ ≫ a :=
    rightDerivedCompIso_hom_naturality_mixed F₀ F₁ U₀ U₁ α τ n
  have h₁ : d₁ ≫ e₂ = e₁ ≫ b :=
    rightDerivedCompIso_hom_naturality_mixed F₁ F₂ U₁ U₂ β σ n
  have hw : a ≫ b = 0 := w
  change d₀ ≫ d₁ = 0
  apply (cancel_mono e₂).mp
  calc
    (d₀ ≫ d₁) ≫ e₂ = d₀ ≫ (d₁ ≫ e₂) := Category.assoc _ _ _
    _ = d₀ ≫ (e₁ ≫ b) := by rw [h₁]
    _ = (d₀ ≫ e₁) ≫ b := (Category.assoc _ _ _).symm
    _ = (e₀ ≫ a) ≫ b := by rw [h₀]
    _ = e₀ ≫ (a ≫ b) := Category.assoc _ _ _
    _ = 0 ≫ e₂ := by rw [hw, comp_zero, zero_comp]

/-- The short complex of the two original mixed postcomposition maps. -/
def postMixedCoefficientRow : ShortComplex (C ⥤ E) :=
  ShortComplex.mk
    (whiskerRight (NatTrans.rightDerived α n) U₀ ≫ whiskerLeft (F₁.rightDerived n) τ)
    (whiskerRight (NatTrans.rightDerived β n) U₁ ≫ whiskerLeft (F₂.rightDerived n) σ) w

/-- The actual derived mixed row uses its independently constructed zero equation. -/
def rightDerivedMixedCoefficientRow : ShortComplex (C ⥤ E) :=
  ShortComplex.mk
    (NatTrans.rightDerived (whiskerRight α U₀ ≫ whiskerLeft F₁ τ) n)
    (NatTrans.rightDerived (whiskerRight β U₁ ≫ whiskerLeft F₂ σ) n)
    (rightDerivedMixedRow_zero F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w)

/-- The three actual endpoint comparisons construct the whole row isomorphism. -/
def rightDerivedMixedCoefficientRowIso :
    rightDerivedMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w ≅
      postMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w :=
  ShortComplex.isoMk (F₀.rightDerivedCompIso U₀ n) (F₁.rightDerivedCompIso U₁ n)
    (F₂.rightDerivedCompIso U₂ n)
    (rightDerivedCompIso_hom_naturality_mixed F₀ F₁ U₀ U₁ α τ n).symm
    (rightDerivedCompIso_hom_naturality_mixed F₁ F₂ U₁ U₂ β σ n).symm

/-- All three components are the original target comparisons. -/
theorem rightDerivedMixedCoefficientRowIso_components :
    (rightDerivedMixedCoefficientRowIso F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).hom.τ₁ =
        (F₀.rightDerivedCompIso U₀ n).hom ∧
    (rightDerivedMixedCoefficientRowIso F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).hom.τ₂ =
        (F₁.rightDerivedCompIso U₁ n).hom ∧
    (rightDerivedMixedCoefficientRowIso F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).hom.τ₃ =
        (F₂.rightDerivedCompIso U₂ n).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Exactness is equivalent for the two whole coefficient rows. -/
theorem rightDerivedMixedCoefficientRow_exact_iff :
    (rightDerivedMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).Exact ↔
      (postMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).Exact :=
  ShortComplex.exact_iff_of_iso
    (rightDerivedMixedCoefficientRowIso F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w)

/-- The same row comparison transports short exactness. -/
theorem rightDerivedMixedCoefficientRow_shortExact_iff :
    (rightDerivedMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).ShortExact ↔
      (postMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).ShortExact :=
  ShortComplex.shortExact_iff_of_iso
    (rightDerivedMixedCoefficientRowIso F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w)

/-- The row isomorphism retains its original source inclusion and projection equations. -/
theorem rightDerivedMixedCoefficientRowIso_squares :
    NatTrans.rightDerived (whiskerRight α U₀ ≫ whiskerLeft F₁ τ) n ≫
        (F₁.rightDerivedCompIso U₁ n).hom =
      (F₀.rightDerivedCompIso U₀ n).hom ≫
        (postMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).f ∧
    NatTrans.rightDerived (whiskerRight β U₁ ≫ whiskerLeft F₂ σ) n ≫
        (F₂.rightDerivedCompIso U₂ n).hom =
      (F₁.rightDerivedCompIso U₁ n).hom ≫
        (postMixedCoefficientRow F₀ F₁ F₂ U₀ U₁ U₂ α β τ σ n w).g :=
  ⟨rightDerivedCompIso_hom_naturality_mixed F₀ F₁ U₀ U₁ α τ n,
    rightDerivedCompIso_hom_naturality_mixed F₁ F₂ U₁ U₂ β σ n⟩

end CategoryTheory.Functor
