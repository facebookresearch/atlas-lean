/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.PostcompositionCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Mixed source and target transport of ordinary derived coefficients

Arbitrary source and target coefficient transformations give two equal
composite transformations. The canonical target comparisons conjugate the
derived composite to the mixed map on postcomposed derived objects.
Every isomorphism-invariant morphism property therefore has the same
value on those original maps. No coefficient transformation is assumed
invertible.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The two raw source/target routes use the same coefficient transformation. -/
theorem targetTransport_coefficient_interchange
    (F F' : C ⥤ D) (U V : D ⥤ E) (α : F ⟶ F') (τ : U ⟶ V) :
    whiskerRight α U ≫ whiskerLeft F' τ =
      whiskerLeft F τ ≫ whiskerRight α V := by
  apply NatTrans.ext
  funext X
  exact τ.naturality (α.app X)

/-- Interchange is retained by the native derived transformation. -/
theorem targetTransport_rightDerived_interchange
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (U V : D ⥤ E) [U.Additive] [V.Additive]
    (α : F ⟶ F') (τ : U ⟶ V) (n : ℕ) :
    NatTrans.rightDerived (whiskerRight α U) n ≫
        NatTrans.rightDerived (whiskerLeft F' τ) n =
      NatTrans.rightDerived (whiskerLeft F τ) n ≫
        NatTrans.rightDerived (whiskerRight α V) n := by
  rw [← NatTrans.rightDerived_comp, ← NatTrans.rightDerived_comp,
    targetTransport_coefficient_interchange]

/-- Mixed coefficients commute with the canonical target comparison. -/
theorem rightDerivedCompIso_hom_naturality_mixed
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (U V : D ⥤ E) [U.Additive] [V.Additive]
    [U.PreservesHomology] [V.PreservesHomology]
    (α : F ⟶ F') (τ : U ⟶ V) (n : ℕ) :
    NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n ≫
        (F'.rightDerivedCompIso V n).hom =
      (F.rightDerivedCompIso U n).hom ≫
        whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ := by
  rw [NatTrans.rightDerived_comp]
  calc
    _ = NatTrans.rightDerived (whiskerRight α U) n ≫
        ((F'.rightDerivedCompIso U n).hom ≫ whiskerLeft (F'.rightDerived n) τ) := by
      rw [Category.assoc, rightDerivedCompIso_hom_naturality_target]
    _ = (NatTrans.rightDerived (whiskerRight α U) n ≫
        (F'.rightDerivedCompIso U n).hom) ≫ whiskerLeft (F'.rightDerived n) τ :=
      (Category.assoc _ _ _).symm
    _ = ((F.rightDerivedCompIso U n).hom ≫
        whiskerRight (NatTrans.rightDerived α n) U) ≫
        whiskerLeft (F'.rightDerived n) τ := by
      rw [rightDerivedCompIso_hom_naturality_coefficient]
    _ = _ := Category.assoc _ _ _

/-- The native derived mixed map is conjugate to the mixed postcomposition map. -/
theorem rightDerivedCompIso_mixed_conjugation
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (U V : D ⥤ E) [U.Additive] [V.Additive]
    [U.PreservesHomology] [V.PreservesHomology]
    (α : F ⟶ F') (τ : U ⟶ V) (n : ℕ) :
    NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n =
      (F.rightDerivedCompIso U n).hom ≫
        whiskerRight (NatTrans.rightDerived α n) U ≫
        whiskerLeft (F'.rightDerived n) τ ≫
        (F'.rightDerivedCompIso V n).inv := by
  apply (cancel_mono (F'.rightDerivedCompIso V n).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    rightDerivedCompIso_hom_naturality_mixed F F' U V α τ n

/-- The original mixed map has the same isomorphism-invariant property after transport. -/
theorem rightDerived_mixed_coefficient_property_iff
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (U V : D ⥤ E) [U.Additive] [V.Additive]
    [U.PreservesHomology] [V.PreservesHomology]
    (α : F ⟶ F') (τ : U ⟶ V) (P : MorphismProperty E) [P.RespectsIso]
    (n : ℕ) (X : C) :
    P ((NatTrans.rightDerived (whiskerRight α U ≫ whiskerLeft F' τ) n).app X) ↔
      P (U.map ((NatTrans.rightDerived α n).app X) ≫
        τ.app ((F'.rightDerived n).obj X)) := by
  let e : Arrow.mk ((NatTrans.rightDerived
      (whiskerRight α U ≫ whiskerLeft F' τ) n).app X) ≅
      Arrow.mk (U.map ((NatTrans.rightDerived α n).app X) ≫
        τ.app ((F'.rightDerived n).obj X)) :=
    Arrow.isoMk ((F.rightDerivedCompIso U n).app X)
      ((F'.rightDerivedCompIso V n).app X) (by
        exact (congrArg (fun f => f.app X)
          (rightDerivedCompIso_hom_naturality_mixed F F' U V α τ n)).symm)
  exact P.arrow_mk_iso_iff e

/-- Mixed source/target transformations compose through the same raw coefficient route. -/
theorem targetTransport_mixed_comp
    (F₀ F₁ F₂ : C ⥤ D) (U₀ U₁ U₂ : D ⥤ E)
    (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) (τ : U₀ ⟶ U₁) (σ : U₁ ⟶ U₂) :
    (whiskerRight α U₀ ≫ whiskerLeft F₁ τ) ≫
        (whiskerRight β U₁ ≫ whiskerLeft F₂ σ) =
      whiskerRight (α ≫ β) U₀ ≫ whiskerLeft F₂ (τ ≫ σ) := by
  apply NatTrans.ext
  funext X
  change (U₀.map (α.app X) ≫ τ.app (F₁.obj X)) ≫
      (U₁.map (β.app X) ≫ σ.app (F₂.obj X)) =
    U₀.map (α.app X ≫ β.app X) ≫ (τ.app (F₂.obj X) ≫ σ.app (F₂.obj X))
  rw [U₀.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (τ.app (F₁.obj X)), ← τ.naturality (β.app X), Category.assoc]

/-- The same mixed composition law holds in every derived degree. -/
theorem targetTransport_rightDerived_mixed_comp
    (F₀ F₁ F₂ : C ⥤ D) [F₀.Additive] [F₁.Additive] [F₂.Additive]
    (U₀ U₁ U₂ : D ⥤ E) [U₀.Additive] [U₁.Additive] [U₂.Additive]
    (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) (τ : U₀ ⟶ U₁) (σ : U₁ ⟶ U₂) (n : ℕ) :
    NatTrans.rightDerived (whiskerRight α U₀ ≫ whiskerLeft F₁ τ) n ≫
        NatTrans.rightDerived (whiskerRight β U₁ ≫ whiskerLeft F₂ σ) n =
      NatTrans.rightDerived (whiskerRight (α ≫ β) U₀ ≫
        whiskerLeft F₂ (τ ≫ σ)) n := by
  rw [← NatTrans.rightDerived_comp, targetTransport_mixed_comp]

end CategoryTheory.Functor
