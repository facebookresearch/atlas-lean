/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Duality.Co

/-!
# Stored structural joins in the two unit-left axiom mirrors

These whole-Iso characteristics read the original default joins before
specializing the tricategory. The left mirror's four nonstructural faces and
terminal are unchanged. The right mirror retains its original inverse
reassociation and left unitor. No arbitrary coherence choice or global unit
law is assumed; equality of the two sides is not proved here.
-/

public section

namespace CategoryTheory.TriDual.Co

open Bicategory TricategoryStruct TricategoryData TricategoryCells
open scoped Pseudofunctor.StrongTrans

universe x w v u

/-- Read the five stored joins of the original Co word, without a global unit law. -/
theorem unit₂LeftIso'_eq
    {B : Type u} [TricategoryCells.{x, w, v, u} B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    let p := (rUnit₂Inv f ▷ₜ g) ▷ₜ h
    let q := α_ₜ f (𝟙 b) g ▷ₜ h
    let r := (f ◁ₜ lUnit₂ g) ▷ₜ h
    let alpha := α_ₜ f g h
    let uu := α_ₜ f (𝟙 b ≫ g) h
    let ell := f ◁ₜ (lUnit₂ g ▷ₜ h)
    let vv := f ◁ₜ α_ₜ (𝟙 b) g h
    let ww := f ◁ₜ lUnit₂ (g ≫ h)
    let xi := α_ₜ (f ≫ 𝟙 b) g h
    let zeta := α_ₜ f (𝟙 b) (g ≫ h)
    let tau := rUnit₂Inv f ▷ₜ (g ≫ h)
    let F1 := whiskerLeftIso (p ≫ q) (assocNatM f (lUnit₂ g) h)
    let F2 := whiskerLeftIso (p ≫ q ≫ uu) (leftUnitorCompWhiskerLeft f g h)
    let F3 := whiskerLeftIso p (whiskerRightIso (pentagonator f (𝟙 b) g h) ww)
    let F4 := whiskerRightIso (assocNatL (rUnit₂Inv f) g h) (zeta ≫ ww)
    let terminal := TriDual.Co.unit₂LeftTerminalIso' f g h
    let D0 := (α_ p q (r ≫ alpha)).symm
    let D1 := α_ p q (uu ≫ ell) ≪≫
      whiskerLeftIso p (α_ q uu ell).symm ≪≫ (α_ p (q ≫ uu) ell).symm
    let D2 := α_ p (q ≫ uu) (vv ≫ ww) ≪≫
      whiskerLeftIso p
        (α_ q uu (vv ≫ ww) ≪≫
          whiskerLeftIso q (α_ uu vv ww).symm ≪≫ (α_ q (uu ≫ vv) ww).symm)
    let D3 := whiskerLeftIso p (α_ xi zeta ww) ≪≫ (α_ p xi (zeta ≫ ww)).symm
    let D4 := α_ alpha tau (zeta ≫ ww)
    TriDual.Co.unit₂LeftIso' f g h =
      Iso.refl (unit₂Src f g h) ≪≫ D0 ≪≫ F1 ≪≫ D1 ≪≫ F2 ≪≫ D2 ≪≫
        F3 ≪≫ D3 ≪≫ F4 ≪≫ D4 ≪≫ terminal := by
  intro p q r alpha uu ell vv ww xi zeta tau F1 F2 F3 F4 terminal D0 D1 D2 D3 D4
  dsimp only [TriDual.Co.unit₂LeftIso', p, q, r, alpha, uu, ell, vv, ww,
    xi, zeta, tau, F1, F2, F3, F4, terminal, D0, D1, D2, D3, D4,
    bicategoricalIsoComp, BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc',
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.left, BicategoricalCoherence.left',
    BicategoricalCoherence.right, BicategoricalCoherence.right',
    BicategoricalCoherence.tensorRight, BicategoricalCoherence.tensorRight',
    BicategoricalCoherence.refl]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, id_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id]

/-- The original stored unit-right mirror has its original inverse-association pack
and its native left-unitor terminal. No global unit law is assumed. -/
theorem unit₂RightIso'_eq
    {B : Type u} [TricategoryCells.{x, w, v, u} B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    let p := (rUnit₂Inv f ▷ₜ g) ▷ₜ h
    let q := α_ₜ f (𝟙 b) g ▷ₜ h
    let r := (f ◁ₜ lUnit₂ g) ▷ₜ h
    let alpha := α_ₜ f g h
    let atom := unitorWhiskerRight f g h
    let Pack := whiskerLeftIso p (α_ q r alpha).symm ≪≫
      (α_ p (q ≫ r) alpha).symm
    TriDual.Co.unit₂RightIso' f g h =
      Pack ≪≫ whiskerRightIso atom alpha ≪≫ λ_ alpha := by
  intro p q r alpha atom Pack
  dsimp only [TriDual.Co.unit₂RightIso', p, q, r, alpha, atom, Pack,
    bicategoricalIsoComp, BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc', BicategoricalCoherence.assoc,
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.left, BicategoricalCoherence.left',
    BicategoricalCoherence.right, BicategoricalCoherence.right',
    BicategoricalCoherence.refl]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id]

end CategoryTheory.TriDual.Co
