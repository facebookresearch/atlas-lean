/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicProjectiveResolution
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Native Ext representatives for a two-object periodic resolution

The specified periodic terms give representatives of Ext by the native
projective-resolution `extMk`. Even-degree representatives use maps from
P₀ killed by d₁₀; odd-degree representatives use maps from P₁ killed by
d₀₁. Native Ext surjectivity and the native boundary criterion are
expressed in these original term charts. Naturality uses the constructed
resolution maps and native Yoneda composition, retaining the native
cochain coordinate minus n.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Abelian CategoryTheory.TwoPeriodicComplexData

universe w u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : TwoPeriodicComplexData C)
variable {Y Y' : C}

/-- The even term chart sends a given cocycle to a cocycle of the native complex. -/
@[reassoc]
theorem evenTerm_closed (n : ℕ) (hn : Even n) (f : D.P₀ ⟶ Y) (hf : D.d₁₀ ≫ f = 0) :
    D.complex.d (n + 1) n ≫ ((D.termIsoEven n hn).hom ≫ f) = 0 := by
  rw [← Category.assoc, D.complex_d_even n hn, Category.assoc, hf, comp_zero]

/-- The odd term chart sends a given cocycle to a cocycle of the native complex. -/
@[reassoc]
theorem oddTerm_closed (n : ℕ) (hn : ¬ Even n) (f : D.P₁ ⟶ Y) (hf : D.d₀₁ ≫ f = 0) :
    D.complex.d (n + 1) n ≫ ((D.termIsoOdd n hn).hom ≫ f) = 0 := by
  rw [← Category.assoc, D.complex_d_odd n hn, Category.assoc, hf, comp_zero]

variable [HasExt.{w} C] [Projective D.P₀] [Projective D.P₁]

/-- The native even-degree Ext class of the specified periodic term map. -/
def evenExtClass (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : Even n) (f : D.P₀ ⟶ Y) (hf : D.d₁₀ ≫ f = 0) : Ext.{w} D.target Y n :=
  (D.projectiveResolution h₀ h₁).extMk ((D.termIsoEven n hn).hom ≫ f) (n + 1) rfl
    (D.evenTerm_closed n hn f hf)

/-- The native odd-degree Ext class of the specified periodic term map. -/
def oddExtClass (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (n : ℕ) (hn : ¬ Even n) (f : D.P₁ ⟶ Y) (hf : D.d₀₁ ≫ f = 0) : Ext.{w} D.target Y n :=
  (D.projectiveResolution h₀ h₁).extMk ((D.termIsoOdd n hn).hom ≫ f) (n + 1) rfl
    (D.oddTerm_closed n hn f hf)

/-- Every Ext class in an even degree has an original P₀ representative. -/
theorem evenExtClass_surjective (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : Even n) (α : Ext.{w} D.target Y n) :
    ∃ (f : D.P₀ ⟶ Y) (hf : D.d₁₀ ≫ f = 0), D.evenExtClass h₀ h₁ n hn f hf = α := by
  obtain ⟨g, hg, hα⟩ := (D.projectiveResolution h₀ h₁).extMk_surjective α (n + 1) rfl
  let f := (D.termIsoEven n hn).inv ≫ g
  have hf : D.d₁₀ ≫ f = 0 := by
    apply (cancel_epi (D.termIsoOdd (n + 1)
      (by simpa only [Nat.even_add_one, not_not] using hn)).hom).1
    simp only [comp_zero, f, Category.assoc]
    rw [← D.complex_d_even_assoc n hn, Iso.hom_inv_id_assoc]
    exact hg
  refine ⟨f, hf, ?_⟩
  simpa only [evenExtClass, f, Iso.hom_inv_id_assoc] using hα

/-- Every Ext class in an odd degree has an original P₁ representative. -/
theorem oddExtClass_surjective (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : ¬ Even n) (α : Ext.{w} D.target Y n) :
    ∃ (f : D.P₁ ⟶ Y) (hf : D.d₀₁ ≫ f = 0), D.oddExtClass h₀ h₁ n hn f hf = α := by
  obtain ⟨g, hg, hα⟩ := (D.projectiveResolution h₀ h₁).extMk_surjective α (n + 1) rfl
  let f := (D.termIsoOdd n hn).inv ≫ g
  have hf : D.d₀₁ ≫ f = 0 := by
    apply (cancel_epi (D.termIsoEven (n + 1)
      (by simpa only [Nat.even_add_one] using hn)).hom).1
    simp only [comp_zero, f, Category.assoc]
    rw [← D.complex_d_odd_assoc n hn, Iso.hom_inv_id_assoc]
    exact hg
  refine ⟨f, hf, ?_⟩
  simpa only [oddExtClass, f, Iso.hom_inv_id_assoc] using hα

/-- The positive even-degree boundary criterion uses the original d₀₁. -/
theorem evenExtClass_eq_zero_iff (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : Even n)
    (f : D.P₀ ⟶ Y) (hf : D.d₁₀ ≫ f = 0) (p : ℕ) (hp : p + 1 = n) :
    D.evenExtClass h₀ h₁ n hn f hf = 0 ↔ ∃ g : D.P₁ ⟶ Y, D.d₀₁ ≫ g = f := by
  subst n
  have hp' : ¬ Even p := by simpa only [Nat.even_add_one] using hn
  rw [evenExtClass, (D.projectiveResolution h₀ h₁).extMk_eq_zero_iff _ _ _ _ p rfl]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(D.termIsoOdd p hp').inv ≫ g, ?_⟩
    apply (cancel_epi (D.termIsoEven (p + 1) hn).hom).1
    rw [D.complex_d, D.differential_odd p hp'] at hg
    simpa only [Category.assoc] using hg
  · rintro ⟨g, hg⟩
    refine ⟨(D.termIsoOdd p hp').hom ≫ g, ?_⟩
    rw [D.complex_d, D.differential_odd p hp']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hg]

/-- The positive odd-degree boundary criterion uses the original d₁₀. -/
theorem oddExtClass_eq_zero_iff (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : ¬ Even n)
    (f : D.P₁ ⟶ Y) (hf : D.d₀₁ ≫ f = 0) (p : ℕ) (hp : p + 1 = n) :
    D.oddExtClass h₀ h₁ n hn f hf = 0 ↔ ∃ g : D.P₀ ⟶ Y, D.d₁₀ ≫ g = f := by
  subst n
  have hp' : Even p := by simpa only [Nat.even_add_one, not_not] using hn
  rw [oddExtClass, (D.projectiveResolution h₀ h₁).extMk_eq_zero_iff _ _ _ _ p rfl]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(D.termIsoEven p hp').inv ≫ g, ?_⟩
    apply (cancel_epi (D.termIsoOdd (p + 1) hn).hom).1
    rw [D.complex_d, D.differential_even p hp'] at hg
    simpa only [Category.assoc] using hg
  · rintro ⟨g, hg⟩
    refine ⟨(D.termIsoEven p hp').hom ≫ g, ?_⟩
    rw [D.complex_d, D.differential_even p hp']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hg]

/-- Coefficient morphisms act by postcomposition on the original even representatives. -/
theorem evenExtClass_coefficient (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : Even n)
    (f : D.P₀ ⟶ Y) (hf : D.d₁₀ ≫ f = 0) (g : Y ⟶ Y') :
    (D.evenExtClass h₀ h₁ n hn f hf).comp (Ext.mk₀ g) (add_zero n) =
      D.evenExtClass h₀ h₁ n hn (f ≫ g) (by simp [← Category.assoc, hf]) := by
  simpa only [evenExtClass, Category.assoc] using
    (D.projectiveResolution h₀ h₁).extMk_comp_mk₀
      ((D.termIsoEven n hn).hom ≫ f) (n + 1) rfl (D.evenTerm_closed n hn f hf) g

/-- Coefficient morphisms act by postcomposition on the original odd representatives. -/
theorem oddExtClass_coefficient (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (n : ℕ) (hn : ¬ Even n)
    (f : D.P₁ ⟶ Y) (hf : D.d₀₁ ≫ f = 0) (g : Y ⟶ Y') :
    (D.oddExtClass h₀ h₁ n hn f hf).comp (Ext.mk₀ g) (add_zero n) =
      D.oddExtClass h₀ h₁ n hn (f ≫ g) (by simp [← Category.assoc, hf]) := by
  simpa only [oddExtClass, Category.assoc] using
    (D.projectiveResolution h₀ h₁).extMk_comp_mk₀
      ((D.termIsoOdd n hn).hom ≫ f) (n + 1) rfl (D.oddTerm_closed n hn f hf) g

namespace Hom

variable {D} {E : TwoPeriodicComplexData C} [Projective E.P₀] [Projective E.P₁]

/-- Compatible periodic data act contravariantly on the native even-degree Ext classes. -/
theorem evenExtClass_source (φ : Hom D E)
    (hD₀ : D.evenShortComplex.Exact) (hD₁ : D.oddShortComplex.Exact)
    (hE₀ : E.evenShortComplex.Exact) (hE₁ : E.oddShortComplex.Exact)
    (n : ℕ) (hn : Even n) (f : E.P₀ ⟶ Y) (hf : E.d₁₀ ≫ f = 0) :
    (Ext.mk₀ φ.targetMap).comp (E.evenExtClass hE₀ hE₁ n hn f hf) (zero_add n) =
      D.evenExtClass hD₀ hD₁ n hn (φ.f₀ ≫ f)
        (by rw [← Category.assoc, φ.comm₁₀, Category.assoc, hf, comp_zero]) := by
  have h := CategoryTheory.ProjectiveResolution.mk₀_comp_extMk
    (R := E.projectiveResolution hE₀ hE₁) ((E.termIsoEven n hn).hom ≫ f) (n + 1) rfl
    (E.evenTerm_closed n hn f hf) (φ.projectiveResolutionHom hD₀ hD₁ hE₀ hE₁)
  simpa only [evenExtClass, projectiveResolutionHom_hom, Category.assoc,
    φ.complexMap_even_assoc n hn] using h

/-- Compatible periodic data act contravariantly on the native odd-degree Ext classes. -/
theorem oddExtClass_source (φ : Hom D E)
    (hD₀ : D.evenShortComplex.Exact) (hD₁ : D.oddShortComplex.Exact)
    (hE₀ : E.evenShortComplex.Exact) (hE₁ : E.oddShortComplex.Exact)
    (n : ℕ) (hn : ¬ Even n) (f : E.P₁ ⟶ Y) (hf : E.d₀₁ ≫ f = 0) :
    (Ext.mk₀ φ.targetMap).comp (E.oddExtClass hE₀ hE₁ n hn f hf) (zero_add n) =
      D.oddExtClass hD₀ hD₁ n hn (φ.f₁ ≫ f)
        (by rw [← Category.assoc, φ.comm₀₁, Category.assoc, hf, comp_zero]) := by
  have h := CategoryTheory.ProjectiveResolution.mk₀_comp_extMk
    (R := E.projectiveResolution hE₀ hE₁) ((E.termIsoOdd n hn).hom ≫ f) (n + 1) rfl
    (E.oddTerm_closed n hn f hf) (φ.projectiveResolutionHom hD₀ hD₁ hE₀ hE₁)
  simpa only [oddExtClass, projectiveResolutionHom_hom, Category.assoc,
    φ.complexMap_odd_assoc n hn] using h

end Hom
end CategoryTheory.TwoPeriodicComplexData
