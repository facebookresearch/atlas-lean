/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingComp
public import MathlibExt.Algebra.Homology.ShortComplex.ProjectiveSplitting
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Tactic.NormNum

/-!
# Composing two concrete split integer sequences

Compose the inclusions `ℤ → ℤ² → ℤ³` into the first factors. The resulting quotient has
the two remaining coordinates. Its universal cofork factors the linear form `y + 2z`,
giving the actual value `29` on the class of `((0,7),11)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace ComposedSplittingIntegerTests

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev Y := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev T := ModuleCat.of ℤ ((ℤ × ℤ) × ℤ)
private def f₁ : Z ⟶ Y := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def g₁ : Y ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private def f₂ : Y ⟶ T := ModuleCat.ofHom (LinearMap.inl ℤ (ℤ × ℤ) ℤ)
private def g₂ : T ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ (ℤ × ℤ) ℤ)
private lemma w₁ : f₁ ≫ g₁ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
private lemma w₂ : f₂ ≫ g₂ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
private abbrev S₁ := ShortComplex.mk f₁ g₁ w₁
private abbrev S₂ := ShortComplex.mk f₂ g₂ w₂

private def splitting₁ : S₁.Splitting where
  r := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  s := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  s_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change ((x, 0) : ℤ × ℤ) + (0, y) = (x, y)
    simp

private def splitting₂ : S₂.Splitting where
  r := ModuleCat.ofHom (LinearMap.fst ℤ (ℤ × ℤ) ℤ)
  s := ModuleCat.ofHom (LinearMap.inr ℤ (ℤ × ℤ) ℤ)
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  s_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨⟨x, y⟩, z⟩
    change (((x, y), 0) : (ℤ × ℤ) × ℤ) + ((0, 0), z) = ((x, y), z)
    simp

private abbrev composed := ShortComplex.Splitting.compLeft splitting₁ splitting₂
private abbrev cofork := ShortComplex.Splitting.compLeftCokernelCofork
  (f₁ := f₁) (g₁ := g₁) (w₁ := w₁) splitting₂
private abbrev universal :=
  ShortComplex.Splitting.compLeftCokernelCoforkIsColimit splitting₁ splitting₂

example : composed.r ((1, 2), 3) = 1 := rfl

example : Projective cofork.pt := ShortComplex.Splitting.projective_X₃ composed

private lemma quotient_first :
    (biprod.fst : cofork.pt ⟶ Z) (cofork.π ((1, 2), 3)) = 2 := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (biprod.lift_fst (splitting₂.r ≫ g₁) g₂))
    ((1, 2), 3)
  change (biprod.fst : cofork.pt ⟶ Z) (cofork.π ((1, 2), 3)) = (2 : ℤ) at h
  exact h

example : (biprod.fst : cofork.pt ⟶ Z) (cofork.π ((1, 2), 3)) = 2 := quotient_first

example : (biprod.snd : cofork.pt ⟶ Z) (cofork.π ((1, 2), 3)) = 3 := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (biprod.lift_snd (splitting₂.r ≫ g₁) g₂))
    ((1, 2), 3)
  change (biprod.snd : cofork.pt ⟶ Z) (cofork.π ((1, 2), 3)) = (3 : ℤ) at h
  exact h

example : cofork.π ((1, 2), 3) ≠ 0 := by
  intro h
  have hx : (2 : ℤ) = 0 := by
    calc
      (2 : ℤ) = (biprod.fst : cofork.pt ⟶ Z).hom (cofork.π ((1, 2), 3)) :=
        quotient_first.symm
      _ = (biprod.fst : cofork.pt ⟶ Z).hom (0 : cofork.pt) :=
        congrArg (biprod.fst : cofork.pt ⟶ Z).hom h
      _ = 0 := map_zero (biprod.fst : cofork.pt ⟶ Z).hom
  exact (by decide : (2 : ℤ) ≠ 0) hx

private def linearForm : T ⟶ Z := ModuleCat.ofHom
  ((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.fst ℤ (ℤ × ℤ) ℤ) +
    (2 : ℤ) • LinearMap.snd ℤ (ℤ × ℤ) ℤ)

private lemma linearForm_zero : (f₁ ≫ f₂) ≫ linearForm = 0 := by
  ext x
  simp [f₁, f₂, linearForm]

private abbrev testCofork := CokernelCofork.ofπ linearForm linearForm_zero

example : universal.desc testCofork (cofork.π ((0, 7), 11)) = (29 : ℤ) := by
  have h := universal.fac testCofork WalkingParallelPair.one
  change cofork.π ≫ universal.desc testCofork = linearForm at h
  have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) ((0, 7), 11)
  change universal.desc testCofork (cofork.π ((0, 7), 11)) = linearForm ((0, 7), 11) at hx
  exact hx.trans (by
    change (7 : ℤ) + 2 * 11 = 29
    norm_num)

end ComposedSplittingIntegerTests
