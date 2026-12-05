/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-!
# Effective cofibrations and their original pushout equalizer

The effective-monomorphism condition belongs to the model's cofibration
class alone. It makes the original map the equalizer of the two literal
inclusions into its pushout along itself.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

/-- The original model's effective-cofibration condition alone. -/
def EffectiveCofibrations (C : Type u) [Category.{v} C] [CategoryWithCofibrations C] : Prop :=
  cofibrations C ≤ MorphismProperty.regularMono C

namespace EffectiveCofibrations

variable {C : Type u} [Category.{v} C] [ModelCategory C] (h : EffectiveCofibrations C)

/-- The regular-monomorphism presentation of a cofibration supplied by effectiveness. -/
def effectivePresentation {A B : C} (f : A ⟶ B) (hf : cofibrations C f) : RegularMono f := by
  letI : IsRegularMono f := h f hf
  exact IsRegularMono.getStruct f

include h in
/-- Original cofibrations are actual monomorphisms at arbitrary endpoints. -/
theorem mono_of_cofibration {A B : C} (f : A ⟶ B) (hf : cofibrations C f) : Mono f := by
  let _ : IsRegularMono f := h f hf
  infer_instance

/-- Effective monomorphism retains the original two pushout inclusions. -/
def originalPushoutEqualizer {A B : C} (f : A ⟶ B) (hf : cofibrations C f) :
    IsLimit (Fork.ofι f (pushout.condition (f := f) (g := f))) := by
  letI : IsRegularMono f := h f hf
  let r : RegularMono f := IsRegularMono.getStruct f
  let k := pushout.desc r.left r.right r.w
  have hk₀ : pushout.inl f f ≫ k = r.left := pushout.inl_desc _ _ _
  have hk₁ : pushout.inr f f ≫ k = r.right := pushout.inr_desc _ _ _
  let g (s : Fork (pushout.inl f f) (pushout.inr f f)) : Fork r.left r.right :=
    Fork.ofι s.ι (by
      rw [← hk₀, ← hk₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun a => a ≫ k) s.condition)
  refine Fork.IsLimit.mk _ (fun s => r.isLimit.lift (g s)) ?_ ?_
  · intro s
    exact Fork.IsLimit.lift_ι r.isLimit
  · intro s m hm
    apply Fork.IsLimit.hom_ext r.isLimit
    have hg : r.isLimit.lift (g s) ≫ f = s.ι :=
      Fork.IsLimit.lift_ι (t := g s) r.isLimit
    exact hm.trans hg.symm


end EffectiveCofibrations
end HomotopicalAlgebra
