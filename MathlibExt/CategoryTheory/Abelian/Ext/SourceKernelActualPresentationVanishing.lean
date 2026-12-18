/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelBoundaryNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Vanishing earned from an actual two-projective source presentation

An actual short exact sequence whose first two objects are projective
forces native Ext from its third object to vanish in degrees at least two.
The proof uses the native contravariant lift and projective Ext vanishing,
rather than a global cohomological-dimension premise. Consequently, an
exact functor mapping the larger source to such a presented object kills
the actual higher source-kernel classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe uC vC wC uD vD wD

/-- **An actual two-projective presentation forces the original higher Ext class to vanish.**
For an Abelian `C` with native `HasExt`, actual short exact `S`,
`[Projective S.X₁]`, `[Projective S.X₂]` and any target `T`,
\(\operatorname{Ext}^{n+2}(S.X_3,T)=0\).
The presentation itself supplies the obstruction lift.

Source: native contravariant Ext exactness and projective source vanishing.
-/
theorem ext_zero_of_actual_two_projective_presentation
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]
    {T : C} (n : ℕ) (α : Ext.{wC} S.X₃ T (n + 2)) : α = 0 := by
  have hp : (mk₀ S.g).comp α (zero_add (n + 2)) = 0 :=
    eq_zero_of_projective (n := n + 1) ((mk₀ S.g).comp α (zero_add (n + 2)))
  have hn : 1 + (n + 1) = n + 2 := by
    calc
      1 + (n + 1) = (n + 1) + 1 := Nat.add_comm _ _
      _ = n + 2 := rfl
  obtain ⟨β, hβ⟩ := contravariant_sequence_exact₃ (hS := hS) (Y := T) α hp (hn₀ := hn)
  have hz : β = 0 := eq_zero_of_projective β
  rw [hz, comp_zero] at hβ
  exact hβ.symm

/-- **An actual presentation of the larger source forces its higher kernel groups to vanish.**
For `r : Retract X Y` in an Abelian category with native Ext, actual
`P → Q → Y` short exact with projective `P,Q` gives
\(K_r^{n+2}(T)=0\) for every original target `T`.

Source: the actual two-projective presentation of `Y`.
-/
theorem kernel_zero_of_actual_two_projective_presentation
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
    {X Y P Q T : C} (r : Retract X Y)
    (i : P ⟶ Q) (p : Q ⟶ Y) (hip : i ≫ p = 0)
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P] [Projective Q]
    (n : ℕ) (k : sourceKernel r (n + 2) T) : k = 0 := by
  apply Subtype.ext
  exact ext_zero_of_actual_two_projective_presentation hS n k.val

/-- **Exact transport kills the higher kernel class when its actual mapped source has this
presentation.**
For independent C/D worlds, exact additive `F : C ⥤ D`, original `r : Retract X Y`,
and an actual short exact `P → Q → F(Y)` with projective `P,Q`,
\(F_*^{\ker}(k)=0\) for `k ∈ K_rⁿ⁺²(Z)`.
No vanishing or injectivity of the desired Ext map is supplied as a premise.

Source: the actual presentation of `F(Y)` and native exact-functor Ext transport.
-/
theorem kernel_map_zero_of_actual_mapped_presentation
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y Z : C} (r : Retract X Y) {P Q : D}
    (i : P ⟶ Q) (p : Q ⟶ F.obj Y) (hip : i ≫ p = 0)
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P] [Projective Q]
    (n : ℕ) (k : sourceKernel r (n + 2) Z) :
    sourceKernelMapExactFunctor F r (n + 2) k = 0 := by
  apply Subtype.ext
  exact ext_zero_of_actual_two_projective_presentation hS n (k.val.mapExactFunctor F)

/-- **A proved nonzero original kernel class then obstructs injectivity of the exact transport.**
For the same actual mapped presentation and `k ∈ K_rⁿ⁺²(Z)` with `k≠0`,
the native kernel map \(F_*^{\ker}\) is not injective.
The zero image is earned from the actual projective presentation.

Source: the original nonzero witness and presentation-derived vanishing.
-/
theorem kernel_map_noninjective_of_actual_mapped_presentation
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y Z : C} (r : Retract X Y) {P Q : D}
    (i : P ⟶ Q) (p : Q ⟶ F.obj Y) (hip : i ≫ p = 0)
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P] [Projective Q]
    (n : ℕ) (k : sourceKernel r (n + 2) Z) (hk : k ≠ 0) :
    ¬ Function.Injective (sourceKernelMapExactFunctor F r (n + 2)) := by
  intro hi
  apply hk
  exact hi ((kernel_map_zero_of_actual_mapped_presentation F r i p hip hS n k).trans
    (sourceKernelMapExactFunctor F r (n + 2)).map_zero.symm)

end CategoryTheory.Abelian.Ext.SourceKernelExact
