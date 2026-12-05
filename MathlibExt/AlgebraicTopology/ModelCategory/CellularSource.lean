/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
public import MathlibExt.CategoryTheory.SmallObject.OriginalCellularCompactness
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-!
# Cellular source data for specified generating families

The original generating cofibration domains and codomains are compact, the original
trivial-cofibration domains are small relative to the original cofibration cells, and
cofibrations are effective monomorphisms. The first three fields refer to the actual
families in the supplied generation data. No localization class or model is an input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w u v

open CategoryTheory Limits MorphismProperty Opposite

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- Exact original cellularity of the specified actual model and generating families. -/
structure CellularSource [ModelCategory C]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    (d : CofibrantGenerationData C κ) : Prop where
  I_domains_compact (i : d.I.toSet) : IsCellularCompact.{w} d.I i.1.left
  I_codomains_compact (i : d.I.toSet) : IsCellularCompact.{w} d.I i.1.right
  J_domains_small (j : d.J.toSet) : IsUniformlySmallRelativeTo.{w} d.I j.1.left
  effectiveCofibrations : cofibrations C ≤ MorphismProperty.regularMono C

namespace CellularSource

variable [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : CellularSource d)

/-- The actual regular-mono presentation of any original cofibration. -/
def effectivePresentation {A B : C} (f : A ⟶ B) (hf : cofibrations C f) : RegularMono f := by
  letI : IsRegularMono f := h.effectiveCofibrations f hf
  exact IsRegularMono.getStruct f

include h in
/-- Original cofibrations are actual monomorphisms at arbitrary endpoints. -/
theorem mono_of_cofibration {A B : C} (f : A ⟶ B) (hf : cofibrations C f) : Mono f := by
  let _ : IsRegularMono f := h.effectiveCofibrations f hf
  infer_instance

/-- Effective monomorphism retains the original two pushout inclusions. -/
def originalPushoutEqualizer {A B : C} (f : A ⟶ B) (hf : cofibrations C f) :
    IsLimit (Fork.ofι f (pushout.condition (f := f) (g := f))) := by
  letI : IsRegularMono f := h.effectiveCofibrations f hf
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

end CellularSource

end HomotopicalAlgebra
