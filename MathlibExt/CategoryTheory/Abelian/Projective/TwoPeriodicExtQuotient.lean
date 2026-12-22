/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.TwoPeriodicExtRepresentatives
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Periodic term-cycle quotients for native Ext

In positive degrees the native Ext group is the additive quotient of the
specified term cocycles by the specified periodic boundaries. The actual
class map is the native periodic extMk map; its kernel and surjectivity
are proved before applying the native additive first-isomorphism theorem.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Abelian CategoryTheory.TwoPeriodicComplexData

universe w u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : TwoPeriodicComplexData C) (Y : C)

/-- The original differential on even-degree Hom coefficients. -/
def evenHomDifferential : (D.P₀ ⟶ Y) →+ (D.P₁ ⟶ Y) where
  toFun f := D.d₁₀ ≫ f
  map_zero' := by simp only [comp_zero]
  map_add' _ _ := Preadditive.comp_add _ _ _

/-- The original differential on odd-degree Hom coefficients. -/
def oddHomDifferential : (D.P₁ ⟶ Y) →+ (D.P₀ ⟶ Y) where
  toFun f := D.d₀₁ ≫ f
  map_zero' := by simp only [comp_zero]
  map_add' _ _ := Preadditive.comp_add _ _ _

/-- The original even term cocycles. -/
def evenCycles : AddSubgroup (D.P₀ ⟶ Y) := (D.evenHomDifferential Y).ker

/-- The original odd term cocycles. -/
def oddCycles : AddSubgroup (D.P₁ ⟶ Y) := (D.oddHomDifferential Y).ker

/-- The original d₀₁ boundaries lie in the original even cocycles. -/
def evenBoundary : (D.P₁ ⟶ Y) →+ D.evenCycles Y where
  toFun g := ⟨D.d₀₁ ≫ g, by
    change D.d₁₀ ≫ (D.d₀₁ ≫ g) = 0
    rw [← Category.assoc, D.zero₁, zero_comp]⟩
  map_zero' := by apply Subtype.ext; simp only [comp_zero]
  map_add' _ _ := by apply Subtype.ext; exact Preadditive.comp_add _ _ _

/-- The original d₁₀ boundaries lie in the original odd cocycles. -/
def oddBoundary : (D.P₀ ⟶ Y) →+ D.oddCycles Y where
  toFun g := ⟨D.d₁₀ ≫ g, by
    change D.d₀₁ ≫ (D.d₁₀ ≫ g) = 0
    rw [← Category.assoc, D.zero₀, zero_comp]⟩
  map_zero' := by apply Subtype.ext; simp only [comp_zero]
  map_add' _ _ := by apply Subtype.ext; exact Preadditive.comp_add _ _ _

/-- The actual even boundaries as a subgroup of actual even cocycles. -/
def evenBoundaries : AddSubgroup (D.evenCycles Y) := (D.evenBoundary Y).range

/-- The actual odd boundaries as a subgroup of actual odd cocycles. -/
def oddBoundaries : AddSubgroup (D.oddCycles Y) := (D.oddBoundary Y).range

variable [HasExt.{w} C] [Projective D.P₀] [Projective D.P₁]

/-- The native even-degree Ext class map on the original term cocycles. -/
def evenClassMap (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : Even n) : D.evenCycles Y →+ Ext.{w} D.target Y n where
  toFun f := D.evenExtClass h₀ h₁ n hn f.val f.property
  map_zero' := by
    simp only [evenExtClass, AddSubgroup.coe_zero, comp_zero,
      CategoryTheory.ProjectiveResolution.extMk_zero]
  map_add' f g := by
    simpa only [evenExtClass, AddSubgroup.coe_add, Preadditive.comp_add] using
      ((D.projectiveResolution h₀ h₁).add_extMk
        ((D.termIsoEven n hn).hom ≫ f.val) ((D.termIsoEven n hn).hom ≫ g.val) (n + 1) rfl
        (D.evenTerm_closed n hn f.val f.property)
        (D.evenTerm_closed n hn g.val g.property)).symm

/-- The native odd-degree Ext class map on the original term cocycles. -/
def oddClassMap (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : ¬ Even n) : D.oddCycles Y →+ Ext.{w} D.target Y n where
  toFun f := D.oddExtClass h₀ h₁ n hn f.val f.property
  map_zero' := by
    simp only [oddExtClass, AddSubgroup.coe_zero, comp_zero,
      CategoryTheory.ProjectiveResolution.extMk_zero]
  map_add' f g := by
    simpa only [oddExtClass, AddSubgroup.coe_add, Preadditive.comp_add] using
      ((D.projectiveResolution h₀ h₁).add_extMk
        ((D.termIsoOdd n hn).hom ≫ f.val) ((D.termIsoOdd n hn).hom ≫ g.val) (n + 1) rfl
        (D.oddTerm_closed n hn f.val f.property)
        (D.oddTerm_closed n hn g.val g.property)).symm

/-- Surjectivity comes from the native Ext representative theorem in the original term chart. -/
theorem evenClassMap_surjective (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : Even n) :
    Function.Surjective (D.evenClassMap Y h₀ h₁ n hn) := by
  intro α
  obtain ⟨f, hf, hα⟩ := D.evenExtClass_surjective h₀ h₁ n hn α
  exact ⟨⟨f, hf⟩, hα⟩

/-- Surjectivity comes from the native Ext representative theorem in the original term chart. -/
theorem oddClassMap_surjective (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : ¬ Even n) :
    Function.Surjective (D.oddClassMap Y h₀ h₁ n hn) := by
  intro α
  obtain ⟨f, hf, hα⟩ := D.oddExtClass_surjective h₀ h₁ n hn α
  exact ⟨⟨f, hf⟩, hα⟩

/-- The positive even class-map kernel is the actual d₀₁ boundary subgroup. -/
theorem evenClassMap_ker (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : Even n) (p : ℕ) (hp : p + 1 = n) :
    (D.evenClassMap Y h₀ h₁ n hn).ker = D.evenBoundaries Y := by
  apply AddSubgroup.ext
  intro f
  change D.evenExtClass h₀ h₁ n hn f.val f.property = 0 ↔
    ∃ g : D.P₁ ⟶ Y, D.evenBoundary Y g = f
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := (D.evenExtClass_eq_zero_iff h₀ h₁ n hn f.val f.property p hp).1 hf
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact (D.evenExtClass_eq_zero_iff h₀ h₁ n hn _ _ p hp).2 ⟨g, rfl⟩

/-- The positive odd class-map kernel is the actual d₁₀ boundary subgroup. -/
theorem oddClassMap_ker (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : ¬ Even n) (p : ℕ) (hp : p + 1 = n) :
    (D.oddClassMap Y h₀ h₁ n hn).ker = D.oddBoundaries Y := by
  apply AddSubgroup.ext
  intro f
  change D.oddExtClass h₀ h₁ n hn f.val f.property = 0 ↔
    ∃ g : D.P₀ ⟶ Y, D.oddBoundary Y g = f
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := (D.oddExtClass_eq_zero_iff h₀ h₁ n hn f.val f.property p hp).1 hf
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact (D.oddExtClass_eq_zero_iff h₀ h₁ n hn _ _ p hp).2 ⟨g, rfl⟩

/-- The original positive even cycle-boundary quotient is the native Ext group. -/
def evenExtQuotientAddEquiv (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : Even n) (p : ℕ) (hp : p + 1 = n) :
    D.evenCycles Y ⧸ D.evenBoundaries Y ≃+ Ext.{w} D.target Y n :=
  (QuotientAddGroup.quotientAddEquivOfEq (D.evenClassMap_ker Y h₀ h₁ n hn p hp).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (D.evenClassMap Y h₀ h₁ n hn)
      (D.evenClassMap_surjective Y h₀ h₁ n hn))

/-- The original positive odd cycle-boundary quotient is the native Ext group. -/
def oddExtQuotientAddEquiv (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : ¬ Even n) (p : ℕ) (hp : p + 1 = n) :
    D.oddCycles Y ⧸ D.oddBoundaries Y ≃+ Ext.{w} D.target Y n :=
  (QuotientAddGroup.quotientAddEquivOfEq (D.oddClassMap_ker Y h₀ h₁ n hn p hp).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (D.oddClassMap Y h₀ h₁ n hn)
      (D.oddClassMap_surjective Y h₀ h₁ n hn))

/-- The even quotient equivalence has the original native class map as its representative value. -/
@[simp]
theorem evenExtQuotientAddEquiv_mk (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : Even n) (p : ℕ) (hp : p + 1 = n)
    (f : D.evenCycles Y) :
    D.evenExtQuotientAddEquiv Y h₀ h₁ n hn p hp (QuotientAddGroup.mk f) =
      D.evenExtClass h₀ h₁ n hn f.val f.property := by
  simp only [evenExtQuotientAddEquiv, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- The odd quotient equivalence has the original native class map as its representative value. -/
@[simp]
theorem oddExtQuotientAddEquiv_mk (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : ¬ Even n) (p : ℕ) (hp : p + 1 = n)
    (f : D.oddCycles Y) :
    D.oddExtQuotientAddEquiv Y h₀ h₁ n hn p hp (QuotientAddGroup.mk f) =
      D.oddExtClass h₀ h₁ n hn f.val f.property := by
  simp only [oddExtQuotientAddEquiv, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

end CategoryTheory.TwoPeriodicComplexData
