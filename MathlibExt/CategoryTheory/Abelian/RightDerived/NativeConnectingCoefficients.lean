/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeSingleCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleShortExactTriangle
import Mathlib.Tactic

/-!
# Original coefficients in the native right-derived connecting map

The original native single triangle gives a connecting map between ordinary right-derived
objects through the original injective single computations. An arbitrary coefficient
transformation induces a morphism of the two native derived triangles. Its homology
connecting square therefore gives the original ordinary coefficient square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives C]

/-- The actual native single-triangle connecting map in ordinary right derivation. -/
def nativeRightDerivedConnecting (F : C ⥤ D) [F.Additive]
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  let T := (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj
    hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor D 0
  let e₃ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₃) n
  let e₁ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  e₃.inv ≫ H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) ≫ e₁.hom

/-- An arbitrary coefficient transformation preserves the actual ordinary connecting map. -/
theorem nativeRightDerivedConnecting_coefficient
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    (NatTrans.rightDerived α n).app S.X₃ ≫ nativeRightDerivedConnecting G n S hS =
      nativeRightDerivedConnecting F n S hS ≫
        (NatTrans.rightDerived α (n + 1)).app S.X₁ := by
  let U := hS.nativeSingleTrianglePlus
  let F' := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let G' := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let τ := Functor.whiskerRight α.rightDerivedFunctorPlus DerivedCategory.Plus.ι
  let TF := F'.mapTriangle.obj U
  let TG := G'.mapTriangle.obj U
  let H := DerivedCategory.homologyFunctor D 0
  letI : NatTrans.CommShift τ ℤ := by dsimp [τ]; infer_instance
  let t : TF ⟶ TG := Triangle.homMk _ _ (τ.app U.obj₁) (τ.app U.obj₂) (τ.app U.obj₃)
    (τ.naturality U.mor₁) (τ.naturality U.mor₂) (by
      dsimp [TF, TG]
      simp only [Category.assoc, NatTrans.shift_app_comm τ (1 : ℤ) U.obj₁,
        NatTrans.naturality_assoc])
  let δF := H.homologySequenceδ TF (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let δG := H.homologySequenceδ TG (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let eF₃ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₃) n
  let eG₃ := InjectiveResolution.nativeSingleComputation G (injectiveResolution S.X₃) n
  let eF₁ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  let eG₁ := InjectiveResolution.nativeSingleComputation G (injectiveResolution S.X₁) (n + 1)
  let a₃ := (H.shift (n : ℤ)).map (τ.app U.obj₃)
  let a₁ := (H.shift ((n + 1 : ℕ) : ℤ)).map (τ.app U.obj₁)
  have hc₃ := InjectiveResolution.nativeSingleComputation_coefficient
    α (injectiveResolution S.X₃) n
  have hc₁ := InjectiveResolution.nativeSingleComputation_coefficient
    α (injectiveResolution S.X₁) (n + 1)
  change a₃ ≫ eG₃.hom = eF₃.hom ≫ (NatTrans.rightDerived α n).app S.X₃ at hc₃
  change a₁ ≫ eG₁.hom = eF₁.hom ≫ (NatTrans.rightDerived α (n + 1)).app S.X₁ at hc₁
  have hi₃ : (NatTrans.rightDerived α n).app S.X₃ ≫ eG₃.inv = eF₃.inv ≫ a₃ := by
    calc
      _ = eF₃.inv ≫ (eF₃.hom ≫ (NatTrans.rightDerived α n).app S.X₃) ≫ eG₃.inv :=
        by simp [Category.assoc]
      _ = eF₃.inv ≫ (a₃ ≫ eG₃.hom) ≫ eG₃.inv := by rw [← hc₃]
      _ = _ := by simp [Category.assoc]
  have hd := H.homologySequenceδ_naturality t (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  change a₃ ≫ δG = δF ≫ a₁ at hd
  change (NatTrans.rightDerived α n).app S.X₃ ≫ (eG₃.inv ≫ δG ≫ eG₁.hom) =
    (eF₃.inv ≫ δF ≫ eF₁.hom) ≫ (NatTrans.rightDerived α (n + 1)).app S.X₁
  calc
    _ = ((NatTrans.rightDerived α n).app S.X₃ ≫ eG₃.inv) ≫ δG ≫ eG₁.hom :=
      by simp only [Category.assoc]
    _ = (eF₃.inv ≫ a₃) ≫ δG ≫ eG₁.hom := by rw [hi₃]
    _ = eF₃.inv ≫ (δF ≫ a₁) ≫ eG₁.hom := by
      simpa only [Category.assoc] using congrArg (fun m => eF₃.inv ≫ m ≫ eG₁.hom) hd
    _ = (eF₃.inv ≫ δF) ≫
        (eF₁.hom ≫ (NatTrans.rightDerived α (n + 1)).app S.X₁) := by
      simpa only [Category.assoc] using congrArg (fun m => (eF₃.inv ≫ δF) ≫ m) hc₁
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.Functor
