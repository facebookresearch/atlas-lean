/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NaturalCoefficientRecovery
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Integer relations and spans of actual Ext classes through an exact functor

An actual scalar-weighted natural coefficient diagram controls the original
integer relation whenever its image vanishes. A genuine natural retract
reflects finite relations and integer spans, without a linearity hypothesis
over an additional coefficient ring or a surjectivity premise for the Ext map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace CategoryTheory.Abelian.Ext

universe u v w t t'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C)

/-- **A weighted coefficient diagram controls every finite integer relation in the kernel.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ and natural $\iota;\pi=d\,\mathrm{id}$,
let $I$ be an arbitrary index type, $s\subset I$ finite, $r_i\in\mathbb Z$ and
$e_i\in\operatorname{Ext}^n(X,Y)$. If $\sum_{i\in s}r_iF_*e_i=0$, then
$d\cdot\sum_{i\in s}r_ie_i=0$ in the original Ext group.
Exact means preservation of finite limits and colimits.

Source: derived here. -/
lemma mapExactFunctor_finite_relation_annihilated
    (d : ℤ) (h : ι ≫ π = d • 𝟙 (𝟭 C)) {I : Type t} (s : Finset I)
    {X Y : C} {n : ℕ} (r : I → ℤ) (e : I → Ext.{w} X Y n)
    (hz : ∑ i ∈ s, r i • (e i).mapExactFunctor F = 0) :
    d • (∑ i ∈ s, r i • e i) = 0 := by
  apply mapExactFunctor_kernel_annihilated_of_natural_coefficients F ι π d h
  change (F.mapExtAddHom X Y n) (∑ i ∈ s, r i • e i) = 0
  simpa only [map_sum, map_zsmul, Functor.mapExtAddHom_apply] using hz

/-- **A genuine natural retract reflects every finite integer relation.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ and natural $\iota;\pi=\mathrm{id}$,
any finite family $e_i\in\operatorname{Ext}^n(X,Y)$ with integer coefficients $r_i$
satisfies $\sum r_iF_*e_i=0\iff\sum r_ie_i=0$.
The family has no independence, projectivity, or resolution hypothesis.

Source: derived here. -/
lemma mapExactFunctor_finite_relation_iff_of_natural_retract
    (h : ι ≫ π = 𝟙 (𝟭 C)) {I : Type t} (s : Finset I)
    {X Y : C} {n : ℕ} (r : I → ℤ) (e : I → Ext.{w} X Y n) :
    (∑ i ∈ s, r i • (e i).mapExactFunctor F = 0) ↔
      ∑ i ∈ s, r i • e i = 0 := by
  have he := mapExactFunctor_eq_zero_iff_of_natural_retract F ι π h
    (∑ i ∈ s, r i • e i)
  simpa only [← Functor.mapExtAddHom_apply, map_sum, map_zsmul] using he

/-- **A genuine natural retract reflects equality of two finite coefficient expressions.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ and natural $\iota;\pi=\mathrm{id}$,
let $s\subset I$, $t\subset J$ be finite and $e_i,f_j\in\operatorname{Ext}^n(X,Y)$.
For integer coefficients $r_i,q_j$, one has
$\sum_{i\in s}r_iF_*e_i=\sum_{j\in t}q_jF_*f_j$
if and only if $\sum_{i\in s}r_ie_i=\sum_{j\in t}q_jf_j$.

Source: derived here. -/
lemma mapExactFunctor_finite_expression_eq_iff_of_natural_retract
    (h : ι ≫ π = 𝟙 (𝟭 C)) {I : Type t} {J : Type t'} (s : Finset I) (t : Finset J)
    {X Y : C} {n : ℕ} (r : I → ℤ) (q : J → ℤ)
    (e : I → Ext.{w} X Y n) (f : J → Ext.{w} X Y n) :
    (∑ i ∈ s, r i • (e i).mapExactFunctor F =
      ∑ j ∈ t, q j • (f j).mapExactFunctor F) ↔
      ∑ i ∈ s, r i • e i = ∑ j ∈ t, q j • f j := by
  have hi := mapExtAddHom_injective_of_natural_retract F ι π h X Y n
  constructor
  · intro he
    apply hi
    simpa only [map_sum, map_zsmul, Functor.mapExtAddHom_apply] using he
  · intro he
    have he' := congrArg (F.mapExtAddHom X Y n) he
    simpa only [map_sum, map_zsmul, Functor.mapExtAddHom_apply] using he'

/-- **A genuine natural retract reflects the integer span of an arbitrary Ext family.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ and natural $\iota;\pi=\mathrm{id}$,
let $e_i\in\operatorname{Ext}^n(X,Y)$ be indexed by an arbitrary type $I$.
Writing $\langle e_i\rangle_{\mathbb Z}$ for the additive subgroup they generate,
$F_*a\in\langle F_*e_i\rangle_{\mathbb Z}\iff a\in\langle e_i\rangle_{\mathbb Z}$.
The forward implication recovers a class in the original integer span.

Source: derived here. -/
lemma mapExactFunctor_integer_span_iff_of_natural_retract
    (h : ι ≫ π = 𝟙 (𝟭 C)) {I : Type t} {X Y : C} {n : ℕ}
    (e : I → Ext.{w} X Y n) (a : Ext.{w} X Y n) :
    a.mapExactFunctor F ∈ AddSubgroup.closure (Set.range (fun i => (e i).mapExactFunctor F)) ↔
      a ∈ AddSubgroup.closure (Set.range e) := by
  have h1 : ι ≫ π = (1 : ℤ) • 𝟙 (𝟭 C) := by simpa only [one_zsmul] using h
  let q := naturalCoefficientRecovery F ι π X Y n
  constructor
  · intro ha
    have hq : AddSubgroup.closure (Set.range (fun i => (e i).mapExactFunctor F)) ≤
        (AddSubgroup.closure (Set.range e)).comap q := by
      apply AddSubgroup.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      change q ((e i).mapExactFunctor F) ∈ AddSubgroup.closure (Set.range e)
      have hi := naturalCoefficientRecovery_mapExactFunctor F ι π 1 h1 (e i)
      change q ((e i).mapExactFunctor F) = (1 : ℤ) • e i at hi
      rw [hi, one_zsmul]
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    have hqa := hq ha
    change q (a.mapExactFunctor F) ∈ AddSubgroup.closure (Set.range e) at hqa
    have hre := naturalCoefficientRecovery_mapExactFunctor F ι π 1 h1 a
    change q (a.mapExactFunctor F) = (1 : ℤ) • a at hre
    simpa only [hre, one_zsmul] using hqa
  · intro ha
    have hf : AddSubgroup.closure (Set.range e) ≤
        (AddSubgroup.closure (Set.range (fun i => (e i).mapExactFunctor F))).comap
          (F.mapExtAddHom X Y n) := by
      apply AddSubgroup.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    exact hf ha

end CategoryTheory.Abelian.Ext
