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

public import MathlibExt.Algebra.Homology.HomComplex.LinearFunctor
public import MathlibExt.CategoryTheory.DGSource.LinearHomComplex

/-!
# Compatibility names for canonical linear Hom homotopies

The signed source and unsigned target homotopies are defined on the existing DGSource linear
Hom complex. These aliases preserve the previously published names; new clients use the
canonical declarations.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uR uC vC

variable (R : Type uR) [Ring R]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear R C]


/-- Compatibility name for the canonical postcomposition cochain formula. -/
abbrev mapLinearOver_post {P L L' : CochainComplex C ℤ} (g : L ⟶ L')
    (n : ℤ) (z : Cochain P L n) :=
  MathlibExt.DGSource.linearHomComplexMap_post_cochain R g n z

/-- Compatibility name for the canonical precomposition cochain formula. -/
abbrev mapLinearOver_pre {P P' L : CochainComplex C ℤ} (f : P' ⟶ P)
    (n : ℤ) (z : Cochain P L n) :=
  MathlibExt.DGSource.linearHomComplexMap_pre_cochain R f n z

/-- Compatibility name for the canonical target Hom homotopy cochain. -/
abbrev linearPostHomotopyCochain (P : CochainComplex C ℤ)
    {L L' : CochainComplex C ℤ} {g₀ g₁ : L ⟶ L'} (h : Homotopy g₀ g₁) :=
  MathlibExt.DGSource.linearHomComplexPostHomotopyCochain R P h

/-- Compatibility name for the canonical target Hom homotopy component formula. -/
@[simp]
abbrev linearPostHomotopyCochain_v (P : CochainComplex C ℤ)
    {L L' : CochainComplex C ℤ} {g₀ g₁ : L ⟶ L'} (h : Homotopy g₀ g₁)
    (n m : ℤ) (hnm : n + (-1) = m) (z : Cochain P L n) :=
  MathlibExt.DGSource.linearHomComplexPostHomotopyCochain_v R P h n m hnm z

/-- Compatibility name for the canonical target Hom homotopy differential. -/
abbrev linearPostHomotopyCochain_delta (P : CochainComplex C ℤ)
    {L L' : CochainComplex C ℤ} {g₀ g₁ : L ⟶ L'} (h : Homotopy g₀ g₁) :=
  MathlibExt.DGSource.linearHomComplexPostHomotopyCochain_delta R P h

/-- Compatibility name for the canonical target Hom homotopy. -/
abbrev linearComplexMapPostHomotopy (P : CochainComplex C ℤ)
    {L L' : CochainComplex C ℤ} {g₀ g₁ : L ⟶ L'} (h : Homotopy g₀ g₁) :=
  MathlibExt.DGSource.linearHomComplexPostHomotopy R P h

/-- Compatibility name for the canonical signed source Hom homotopy cochain. -/
abbrev linearPreHomotopyCochain {P P' : CochainComplex C ℤ}
    {f₀ f₁ : P' ⟶ P} (h : Homotopy f₀ f₁) (L : CochainComplex C ℤ) :=
  MathlibExt.DGSource.linearHomComplexPreHomotopyCochain R h L

/-- Compatibility name for the canonical signed source Hom homotopy component formula. -/
@[simp]
abbrev linearPreHomotopyCochain_v {P P' : CochainComplex C ℤ}
    {f₀ f₁ : P' ⟶ P} (h : Homotopy f₀ f₁) (L : CochainComplex C ℤ)
    (n m : ℤ) (hnm : n + (-1) = m) (z : Cochain P L n) :=
  MathlibExt.DGSource.linearHomComplexPreHomotopyCochain_v R h L n m hnm z

/-- Compatibility name for the canonical signed source Hom homotopy differential. -/
abbrev linearPreHomotopyCochain_delta {P P' : CochainComplex C ℤ}
    {f₀ f₁ : P' ⟶ P} (h : Homotopy f₀ f₁) (L : CochainComplex C ℤ) :=
  MathlibExt.DGSource.linearHomComplexPreHomotopyCochain_delta R h L

/-- Compatibility name for the canonical signed source Hom homotopy. -/
abbrev linearComplexMapPreHomotopy {P P' : CochainComplex C ℤ}
    {f₀ f₁ : P' ⟶ P} (h : Homotopy f₀ f₁) (L : CochainComplex C ℤ) :=
  MathlibExt.DGSource.linearHomComplexPreHomotopy R h L

end CochainComplex.HomComplex
