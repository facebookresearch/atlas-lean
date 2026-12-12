/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BalanceExactPostcomposition
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ExactPostcomposition

/-!
# Coefficient naturality of exact target balance

An arbitrary natural transformation between exact additive target functors
acts through the native coefficient maps on both partial left derivations.
These maps commute with the existing canonical balance comparison.

The proof uses the original exact-target balance square, Main's native
postcomposition coefficient naturality, and naturality of the actual
target transformation on the original balance map. It does not replace
the balance factories or their degree-zero unit maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u₂ v₂ uE vE uD vD

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [ProjectivePartialExact F]
  (H H' : E ⥤ D) [H.Additive] [H'.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits H'] [PreservesFiniteColimits H']

/-- Let F be biadditive between abelian categories with projective
resolutions in both sources, and let its projective-input partial functors
preserve homology. For exact additive H,H' : E ⥤ D and any natural
transformation τ : H → H', the native partial-derived coefficient maps
commute with the canonical balance of F postcomposed by H and H'.
Neither invertibility of τ nor faithfulness of a target functor is required. -/
@[reassoc]
theorem leftDerivedBalanceObjectIso_exact_target_naturality
    (τ : H ⟶ H') (X : C₁) (Y : C₂) (n : ℕ) :
    (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X ≫
      (leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj H') X Y n).hom =
        (leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj H) X Y n).hom ≫
          (NatTrans.leftDerived (whiskerLeft (F.obj X) τ) n).app Y := by
  let A := ((F.flip.obj Y).leftDerived n).obj X
  let B := ((F.obj X).leftDerived n).obj Y
  let b := leftDerivedBalanceObjectIso F X Y n
  let c₁ := ((F.flip.obj Y).leftDerivedCompIsoOfPreservesHomology H n).app X
  let c₁' := ((F.flip.obj Y).leftDerivedCompIsoOfPreservesHomology H' n).app X
  let c₂ := ((F.obj X).leftDerivedCompIsoOfPreservesHomology H n).app Y
  let c₂' := ((F.obj X).leftDerivedCompIsoOfPreservesHomology H' n).app Y
  let bH := leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj H) X Y n
  let bH' := leftDerivedBalanceObjectIso (F ⋙ (whiskeringRight C₂ E D).obj H') X Y n
  let d₁ := (NatTrans.leftDerived (whiskerLeft (F.flip.obj Y) τ) n).app X
  let d₂ := (NatTrans.leftDerived (whiskerLeft (F.obj X) τ) n).app Y
  have h₁ : τ.app A ≫ c₁'.hom = c₁.hom ≫ d₁ := by
    simpa only [NatTrans.comp_app, whiskerLeft_app] using
      congrArg (fun α => α.app X)
        (leftDerivedCompIsoOfPreservesHomology_hom_naturality_postcomposition
          (F.flip.obj Y) τ n)
  have h₂ : τ.app B ≫ c₂'.hom = c₂.hom ≫ d₂ := by
    simpa only [NatTrans.comp_app, whiskerLeft_app] using
      congrArg (fun α => α.app Y)
        (leftDerivedCompIsoOfPreservesHomology_hom_naturality_postcomposition
          (F.obj X) τ n)
  have hH : c₁.hom ≫ bH.hom = H.map b.hom ≫ c₂.hom :=
    leftDerivedBalanceObjectIso_exact_postcomposition F H X Y n
  have hH' : c₁'.hom ≫ bH'.hom = H'.map b.hom ≫ c₂'.hom :=
    leftDerivedBalanceObjectIso_exact_postcomposition F H' X Y n
  have hτ : H.map b.hom ≫ τ.app B = τ.app A ≫ H'.map b.hom := τ.naturality b.hom
  change d₁ ≫ bH'.hom = bH.hom ≫ d₂
  apply (cancel_epi c₁.hom).mp
  calc
    _ = τ.app A ≫ c₁'.hom ≫ bH'.hom := by rw [← Category.assoc, ← h₁, Category.assoc]
    _ = τ.app A ≫ H'.map b.hom ≫ c₂'.hom := by rw [hH']
    _ = H.map b.hom ≫ τ.app B ≫ c₂'.hom := by rw [← Category.assoc, ← hτ, Category.assoc]
    _ = H.map b.hom ≫ c₂.hom ≫ d₂ := by rw [h₂]
    _ = (c₁.hom ≫ bH.hom) ≫ d₂ := by rw [← Category.assoc, ← hH]
    _ = _ := Category.assoc _ _ _

end CategoryTheory.Functor
