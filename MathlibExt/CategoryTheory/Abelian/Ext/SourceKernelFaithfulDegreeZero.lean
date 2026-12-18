/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractExactFunctor

/-!
# Structural degree-zero faithfulness of native kernel transport

An exact additive faithful functor is injective on the original degree-zero
source-kernel classes. Native `mk₀` bijectivity reduces the proof to the
actual faithful map on Hom. The result makes no positive-degree claim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe uC vC wC uD vD wD

/-- **A faithful exact functor is injective on the actual degree-zero source kernel.**
For independent C/D worlds, exact additive faithful `F : C ⥤ D`, original
`r : Retract X Y` and target `Z`,
\(F_*^{\ker}:K_r^0(Z)\to K_{Fr}^0(FZ)\) is injective.
Faithfulness is used on the actual Hom representatives, without a positive-degree assertion.

Source: native degree-zero Ext bijectivity and actual functor faithfulness.
-/
theorem kernel_map_injective_degree_zero_of_faithful
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful] {X Y Z : C} (r : Retract X Y) :
    Function.Injective (sourceKernelMapExactFunctor F r 0 (Z := Z)) := by
  intro k ℓ hkℓ
  obtain ⟨f, hf⟩ := (mk₀_bijective (X := Y) (Y := Z)).2 k.val
  obtain ⟨g, hg⟩ := (mk₀_bijective (X := Y) (Y := Z)).2 ℓ.val
  apply Subtype.ext
  rw [← hf, ← hg]
  apply congrArg (fun a : Y ⟶ Z => mk₀ a)
  apply F.map_injective
  apply (mk₀_bijective (X := F.obj Y) (Y := F.obj Z)).1
  have hv := congrArg (fun a : sourceKernel (r.map F) 0 (F.obj Z) => a.val) hkℓ
  change k.val.mapExactFunctor F = ℓ.val.mapExactFunctor F at hv
  rw [← hf, ← hg, mapExactFunctor_mk₀, mapExactFunctor_mk₀] at hv
  exact hv

end CategoryTheory.Abelian.Ext.SourceKernelExact
