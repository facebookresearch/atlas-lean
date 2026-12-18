/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Splitting and exact-functor reflection of the actual extension class

The native covariant Ext sequence in degree zero identifies the vanishing of
the class of a short exact sequence with a section of its quotient map.
A full faithful exact functor reflects that section, and therefore reflects
vanishing of the actual extension class without an injective or projective
preservation assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **The actual Ext-one class vanishes exactly when the quotient admits a section.**
Fix abelian $C:\mathrm{Type}\,u_C$ with Hom universe $v_C$ and
$\mathrm{HasExt}^{w_C}C$. For a short exact sequence
$S_1\xrightarrow{f}S_2\xrightarrow{g}S_3$, its native class
$[S]\in\operatorname{Ext}^1_C(S_3,S_1)$ satisfies
$[S]=0\iff\exists r:S_3\to S_2,\ r;g=\mathrm{id}_{S_3}$.

Source: derived here. -/
lemma extClass_eq_zero_iff_exists_section :
    hS.extClass = (0 : Ext.{wC} S.X₃ S.X₁ 1) ↔
      ∃ r : S.X₃ ⟶ S.X₂, r ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro hz
    have hc : (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := by
      simp only [hz, Ext.comp_zero]
    obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ (X := S.X₃) hS
      (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) hc
    obtain ⟨r, hr⟩ := (Ext.mk₀_bijective S.X₃ S.X₂).surjective e
    refine ⟨r, (Ext.mk₀_bijective S.X₃ S.X₃).injective ?_⟩
    simpa only [← hr, Ext.mk₀_comp_mk₀] using he
  · rintro ⟨r, hr⟩
    have hc : (Ext.mk₀ (r ≫ S.g)).comp hS.extClass (zero_add 1) = 0 := by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
        ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]
    simpa only [hr, Ext.mk₀_id_comp] using hc

/-- **Absence of a section gives a nonzero actual extension class.**
Fix abelian $C:\mathrm{Type}\,u_C$ with Hom universe $v_C$ and
$\mathrm{HasExt}^{w_C}C$. For short exact $S$, if no arrow $r:S_3\to S_2$ satisfies
$r;S.g=\mathrm{id}_{S_3}$, then $[S]\ne0$ in $\operatorname{Ext}^1_C(S_3,S_1)$.

Source: derived here. -/
lemma extClass_ne_zero_of_no_section
    (hn : ¬ ∃ r : S.X₃ ⟶ S.X₂, r ≫ S.g = 𝟙 S.X₃) :
    hS.extClass ≠ (0 : Ext.{wC} S.X₃ S.X₁ 1) := by
  intro hz
  exact hn ((extClass_eq_zero_iff_exists_section hS).mp hz)

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.Full] [F.Faithful]

/-- **A full faithful exact functor reflects vanishing of an actual extension class.**
Fix abelian categories $C:\mathrm{Type}\,u_C$ and $D:\mathrm{Type}\,u_D$ with Hom
universes $v_C,v_D$ and Ext universes $w_C,w_D$. Let $F:C\to D$ be additive,
full and faithful, preserving finite limits and colimits. For short exact $S$,
$F_*[S]=0\iff[S]=0$ in the native Ext-one groups. A section of $F(S.g)$ is lifted
by fullness, and its defining equality is reflected by faithfulness.

Source: derived here. -/
lemma mapExactFunctor_extClass_eq_zero_iff :
    (hS.extClass.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj S.X₁) 1) = 0 ↔
      hS.extClass = (0 : Ext.{wC} S.X₃ S.X₁ 1) := by
  rw [Ext.mapExactFunctor_extClass, extClass_eq_zero_iff_exists_section,
    extClass_eq_zero_iff_exists_section]
  constructor
  · rintro ⟨r, hr⟩
    change r ≫ F.map S.g = 𝟙 (F.obj S.X₃) at hr
    refine ⟨F.preimage r, F.map_injective ?_⟩
    simpa only [Functor.map_comp, Functor.map_preimage, Functor.map_id] using hr
  · rintro ⟨r, hr⟩
    refine ⟨F.map r, ?_⟩
    change F.map r ≫ F.map S.g = 𝟙 (F.obj S.X₃)
    rw [← Functor.map_comp, hr, Functor.map_id]

/-- **A full faithful exact functor preserves a nonzero actual extension class.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and Ext universes $w_C,w_D$.
For an additive full faithful $F:C\to D$ preserving finite limits and colimits,
every short exact sequence $S$ with $[S]\ne0$ satisfies $F_*[S]\ne0$.

Source: derived here. -/
lemma mapExactFunctor_extClass_ne_zero (hn : hS.extClass ≠ 0) :
    (hS.extClass.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj S.X₁) 1) ≠ 0 := by
  intro hz
  exact hn ((mapExactFunctor_extClass_eq_zero_iff hS F).mp hz)

end CategoryTheory.ShortComplex.ShortExact
