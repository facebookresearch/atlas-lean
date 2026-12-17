/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckCompositionMap

/-!
# Coefficient naturality of the chosen singleton-resolution model

The existing singleton-resolution Iso is normalized by the native unit on
the same chosen injective resolution. An additive transformation
\(\alpha:F\to G\) commutes with this normalization by the native derived
coefficient-unit equation. The comparison and resolution are both the
existing ones; no new resolution or derived-functor factory is introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Normalization by the same resolution unit.** The singleton model
followed by the actual unit on \(I_X\) is the derived image of the existing
singleton-to-resolution Iso.

Source: derived here. -/
@[reassoc]
theorem nativeFirstDerivedSingleResolutionIso_unit (F : C ⥤ D) [F.Additive] (X : C) :
    (F.nativeFirstDerivedSingleResolutionIso).hom.app X ≫
        F.rightDerivedFunctorPlusUnith.app (RightDerivedFunctorPlusSingle.resPlus.obj X) =
      F.rightDerivedFunctorPlus.map
        (RightDerivedFunctorPlusSingle.singleIsoResPlusQh.hom.app X) := by
  simp [nativeFirstDerivedSingleResolutionIso, RightDerivedFunctorPlusSingle.resDerivedIso,
    Category.assoc]

/-- **Singleton model coefficient square.** The native transformation
\(R^+\alpha\) acts on the same original singleton and the same chosen
resolution model. The normalization is the actual native coefficient unit.

Source: derived here. -/
@[reassoc]
theorem nativeFirstDerivedSingleResolutionIso_coefficient_naturality
    (α : F ⟶ G) (X : C) :
    α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≫
        (G.nativeFirstDerivedSingleResolutionIso).hom.app X =
      (F.nativeFirstDerivedSingleResolutionIso).hom.app X ≫
        DerivedCategory.Plus.Qh.map
          (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X)) := by
  let I := RightDerivedFunctorPlusSingle.resPlus.obj X
  let uG := G.rightDerivedFunctorPlusUnith.app I
  let e := RightDerivedFunctorPlusSingle.singleIsoResPlusQh.app X
  letI : IsIso uG := by dsimp [uG, I]; infer_instance
  apply (cancel_mono uG).mp
  have hF := nativeFirstDerivedSingleResolutionIso_unit F X
  have hG := nativeFirstDerivedSingleResolutionIso_unit G X
  have hc := α.rightDerivedFunctorPlus_fach_app I
  have hn := α.rightDerivedFunctorPlus.naturality e.hom
  calc
    _ = α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≫
        G.rightDerivedFunctorPlus.map e.hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => α.rightDerivedFunctorPlus.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≫ k) hG
    _ = F.rightDerivedFunctorPlus.map e.hom ≫
        α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj I) := hn.symm
    _ = ((F.nativeFirstDerivedSingleResolutionIso).hom.app X ≫
        F.rightDerivedFunctorPlusUnith.app I) ≫
          α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Qh.obj I) := by
      rw [hF]
    _ = (F.nativeFirstDerivedSingleResolutionIso).hom.app X ≫
        (DerivedCategory.Plus.Qh.map (α.mapHomotopyCategoryPlus.app I) ≫ uG) := by
      rw [Category.assoc, hc]
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.Functor
