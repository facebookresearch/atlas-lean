/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionPowers
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Projective-dimension obstructions from nonsplit self-extensions

An actual nonsplit self-extension with projective middle term supplies
nonzero native Yoneda powers in every positive Ext degree. Native
projective-dimension vanishing therefore rules out every finite bound.
The projective dimension of its endpoint object is top.

The obstruction is derived from the original injection's lack of a
retraction. No nonzero higher Ext class or infinite dimension is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X P : C} {i : X ⟶ P} {p : P ⟶ X} {hip : i ≫ p = 0}

/-- An actual nonsplit self-extension with projective middle has nontrivial positive self-Ext. -/
theorem nontrivial_selfExt_of_nonsplit_selfExtension
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]
    (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) (n : ℕ) : Nontrivial (Ext X X (n + 1)) :=
  nontrivial_of_ne (selfExtensionPower hS (n + 1)) 0 (selfExtensionPower_ne_zero hS hn n)

/-- No strict finite projective-dimension bound is compatible with the actual self-extension. -/
theorem not_hasProjectiveDimensionLT_of_nonsplit_selfExtension
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]
    (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) (n : ℕ) : ¬ HasProjectiveDimensionLT X n := by
  intro hdim
  letI := hdim
  exact selfExtensionPower_ne_zero hS hn n
    (Ext.eq_zero_of_hasProjectiveDimensionLT (selfExtensionPower hS (n + 1)) n
      (Nat.le_succ n))

/-- No finite projective-dimension upper bound is compatible with the actual self-extension. -/
theorem not_hasProjectiveDimensionLE_of_nonsplit_selfExtension
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]
    (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) (n : ℕ) : ¬ HasProjectiveDimensionLE X n := by
  intro hdim
  letI := hdim
  exact selfExtensionPower_ne_zero hS hn n
    (Ext.eq_zero_of_hasProjectiveDimensionLT (selfExtensionPower hS (n + 1)) (n + 1)
      (le_refl (n + 1)))

/-- The endpoint of the actual nonsplit self-extension is not projective. -/
theorem not_projective_of_nonsplit_selfExtension
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]
    (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) : ¬ Projective X := by
  intro hX
  letI := hX
  exact not_hasProjectiveDimensionLE_of_nonsplit_selfExtension hS hn 0 inferInstance

/-- The native projective dimension of the endpoint is top. -/
theorem projectiveDimension_eq_top_of_nonsplit_selfExtension
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]
    (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) : projectiveDimension X = ⊤ := by
  by_contra hdim
  obtain ⟨n, hnDim⟩ := (projectiveDimension_ne_top_iff X).mp hdim
  exact not_hasProjectiveDimensionLE_of_nonsplit_selfExtension hS hn n hnDim

end CategoryTheory.Abelian.Ext
