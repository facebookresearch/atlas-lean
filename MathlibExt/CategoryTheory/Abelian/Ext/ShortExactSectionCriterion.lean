/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Vanishing of the native extension class and an actual section

The native covariant Ext exact sequence and its degree-zero Hom equivalence
identify vanishing of an original short exact sequence's class with an actual
section of its projection. The reverse direction uses the native Yoneda
composition law. No Ext comparison factory or chosen resolution is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **The native extension class vanishes exactly when the original projection has a section.**
Fix $C:\mathrm{Type}\,u$ with $\mathrm{Category}^{v}$, an abelian structure,
native $\mathrm{HasExt}^{w}$, and an original short exact sequence
$S=(X_1\to^f X_2\to^g X_3)$ with its actual witness $h_S$.
Its native class $[S]\in\operatorname{Ext}^{1}(X_3,X_1)$ satisfies
$[S]=0\iff\exists s:X_3\to X_2,\ s;g=\mathrm{id}_{X_3}$.
The native covariant Ext sequence lifts the degree-zero identity when the class
is zero; the native degree-zero Hom equivalence yields the actual section.
Conversely, precomposing the native identity $g;[S]=0$ by a section and applying
the native degree-zero Yoneda composition law forces the class to vanish.
No splitting, comparison isomorphism or acyclicity is an input premise.

Source: derived here. -/
lemma extClass_eq_zero_iff_exists_section :
    hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1) ↔
      ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro hz
    have hx : (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := by
      simpa only [Ext.mk₀_id_comp] using hz
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS
      (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) hx
    obtain ⟨s, hs⟩ := (Ext.mk₀_bijective S.X₃ S.X₂).2 a
    rw [← hs, Ext.mk₀_comp_mk₀] at ha
    exact ⟨s, (Ext.mk₀_bijective S.X₃ S.X₃).1 ha⟩
  · rintro ⟨s, hs⟩
    have hc := congrArg (fun a : Ext S.X₂ S.X₁ 1 =>
      (Ext.mk₀ s).comp a (zero_add 1)) hS.comp_extClass
    simpa only [Ext.mk₀_comp_mk₀_assoc, hs, Ext.mk₀_id_comp, Ext.comp_zero] using hc

/-- **The native extension class vanishes exactly when the original inclusion has a retraction.**
Fix $C:\mathrm{Type}\,u$ with $\mathrm{Category}^{v}$, an abelian structure,
native $\mathrm{HasExt}^{w}$, and an original short exact sequence
$S=(X_1\to^f X_2\to^g X_3)$ with its actual witness $h_S$.
Its native class satisfies $[S]=0\iff\exists r:X_2\to X_1,\ f;r=\mathrm{id}_{X_1}$.
The native contravariant Ext sequence lifts the degree-zero identity; the
degree-zero Hom equivalence identifies that lift with an actual retraction.
The reverse implication follows from $[S];f=0$ and native Yoneda composition.
Only the original abelian and Ext structures are used; no fullness, chosen
resolution or expected splitting outcome is assumed.

Source: derived here. -/
lemma extClass_eq_zero_iff_exists_retraction :
    hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1) ↔
      ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  constructor
  · intro hz
    have hx : hS.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) = 0 := by
      simpa only [Ext.comp_mk₀_id] using hz
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁
      (Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) hx
    obtain ⟨r, hr⟩ := (Ext.mk₀_bijective S.X₂ S.X₁).2 a
    rw [← hr, Ext.mk₀_comp_mk₀] at ha
    exact ⟨r, (Ext.mk₀_bijective S.X₁ S.X₁).1 ha⟩
  · rintro ⟨r, hr⟩
    have hc := congrArg (fun a : Ext S.X₃ S.X₂ 1 =>
      a.comp (Ext.mk₀ r) (add_zero 1)) hS.extClass_comp
    simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hr,
      Ext.comp_mk₀_id, Ext.zero_comp] using hc

end CategoryTheory.ShortComplex.ShortExact
