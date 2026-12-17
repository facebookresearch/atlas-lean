/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingExact

/-! # The next exact segment of the original native right-derived connecting map -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasInjectiveResolutions A] [EnoughInjectives A]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The original native connecting map has zero composite with the next original inclusion. -/
@[reassoc (attr := simp)]
theorem nativeRightDerivedConnecting_comp_zero (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    nativeRightDerivedConnecting F n S hS ≫ (F.rightDerived (n + 1)).map S.f = 0 := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor B 0
  have hT : T ∈ distTriang (DerivedCategory B) :=
    Q.map_distinguished _ hS.nativeSingleTrianglePlus_distinguished
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  have hz : δH ≫ (H.shift ((n + 1 : ℕ) : ℤ)).map T.mor₁ = 0 :=
    H.homologySequenceδ_comp T hT _ _ (by omega)
  let I₁ := injectiveResolution S.X₁
  let I₂ := injectiveResolution S.X₂
  let e₁ := InjectiveResolution.nativeSingleComputation F I₁ (n + 1)
  let e₂ := InjectiveResolution.nativeSingleComputation F I₂ (n + 1)
  let e₃ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₃) n
  have hm := InjectiveResolution.nativeSingleComputation_hom_naturality
    F S.f I₁ I₂ (InjectiveResolution.desc S.f I₂ I₁)
    (InjectiveResolution.desc_commutes_zero S.f I₂ I₁) (n + 1)
  change (H.shift ((n + 1 : ℕ) : ℤ)).map T.mor₁ ≫ e₂.hom =
    e₁.hom ≫ (F.rightDerived (n + 1)).map S.f at hm
  calc
    _ = e₃.inv ≫ (δH ≫ (e₁.hom ≫ (F.rightDerived (n + 1)).map S.f)) := by
      simp only [nativeRightDerivedConnecting, Category.assoc]
    _ = e₃.inv ≫ (δH ≫ ((H.shift ((n + 1 : ℕ) : ℤ)).map T.mor₁ ≫ e₂.hom)) := by
      rw [← hm]
    _ = e₃.inv ≫ ((δH ≫ (H.shift ((n + 1 : ℕ) : ℤ)).map T.mor₁) ≫ e₂.hom) := by
      rw [Category.assoc]
    _ = _ := by rw [hz, zero_comp, comp_zero]

/-- The native connecting map and next original right-derived inclusion form a short complex. -/
def nativeRightDerivedConnectingLeftShortComplex (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) : ShortComplex B :=
  ShortComplex.mk _ _ (nativeRightDerivedConnecting_comp_zero F n S hS)

/-- The native connecting/inclusion segment is exact by the mapped single triangle. -/
theorem nativeRightDerivedConnecting_left_exact (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    (nativeRightDerivedConnectingLeftShortComplex F n S hS).Exact := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor B 0
  have hT : T ∈ distTriang (DerivedCategory B) :=
    Q.map_distinguished _ hS.nativeSingleTrianglePlus_distinguished
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let hz := H.homologySequenceδ_comp T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let T₀ := ShortComplex.mk _ _ hz
  have hT₀ : T₀.Exact := H.homologySequence_exact₁ T hT _ _ (by omega)
  let I₁ := injectiveResolution S.X₁
  let I₂ := injectiveResolution S.X₂
  let e₁ := InjectiveResolution.nativeSingleComputation F I₁ (n + 1)
  let e₂ := InjectiveResolution.nativeSingleComputation F I₂ (n + 1)
  let e₃ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₃) n
  have hm := InjectiveResolution.nativeSingleComputation_hom_naturality
    F S.f I₁ I₂ (InjectiveResolution.desc S.f I₂ I₁)
    (InjectiveResolution.desc_commutes_zero S.f I₂ I₁) (n + 1)
  change (H.shift ((n + 1 : ℕ) : ℤ)).map T.mor₁ ≫ e₂.hom =
    e₁.hom ≫ (F.rightDerived (n + 1)).map S.f at hm
  let e : T₀ ≅ nativeRightDerivedConnectingLeftShortComplex F n S hS :=
    ShortComplex.isoMk e₃ e₁ e₂ (by
      change e₃.hom ≫ (e₃.inv ≫ δH ≫ e₁.hom) = δH ≫ e₁.hom
      simp only [Iso.hom_inv_id_assoc]) hm.symm
  exact ShortComplex.exact_of_iso e hT₀

/-- The normalized degree-zero obstruction kills the next original derived inclusion. -/
@[reassoc (attr := simp)]
theorem nativeRightDerivedZeroConnecting_comp_zero (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    nativeRightDerivedZeroConnecting F S hS ≫ (F.rightDerived 1).map S.f = 0 := by
  rw [nativeRightDerivedZeroConnecting, Category.assoc,
    nativeRightDerivedConnecting_comp_zero, comp_zero]

/-- The normalized obstruction and the next original derived inclusion form their short complex. -/
def nativeRightDerivedZeroConnectingLeftShortComplex (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) : ShortComplex B :=
  ShortComplex.mk _ _ (nativeRightDerivedZeroConnecting_comp_zero F S hS)

/-- Left exactness gives the next exact segment from the original coefficient object. -/
theorem nativeRightDerivedZeroConnecting_left_exact (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    (nativeRightDerivedZeroConnectingLeftShortComplex F S hS).Exact := by
  let e₃ := F.rightDerivedZeroIsoSelf.app S.X₃
  let e : nativeRightDerivedConnectingLeftShortComplex F 0 S hS ≅
      nativeRightDerivedZeroConnectingLeftShortComplex F S hS :=
    ShortComplex.isoMk e₃ (Iso.refl _) (Iso.refl _) (by
      change e₃.hom ≫ (F.toRightDerivedZero.app S.X₃ ≫
          nativeRightDerivedConnecting F 0 S hS) = nativeRightDerivedConnecting F 0 S hS ≫ 𝟙 _
      simp only [← Category.assoc, rightDerivedZeroIsoSelf_hom_inv_id_app,
        Category.id_comp, Category.comp_id]) (by simp)
  exact ShortComplex.exact_of_iso e (nativeRightDerivedConnecting_left_exact F 0 S hS)

end CategoryTheory.Functor
