/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Comparison
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Equality comparisons of cubical rectangles

In a strict target, a rectangle whose given middle interchanger is equality
transport has a complete composite comparison given by equality transport.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w v u

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]

/-- All six structural stages retain a single equality comparison when the
  given middle interchanger is equality transport. -/
theorem rectangleComparison_eqToIso {x₀ x₁ x₂ y₁ y₂ z₂ : D}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (d : x₂ ⟶ y₂)
    (e : x₁ ⟶ y₁) (t : y₁ ⟶ y₂) (v : y₂ ⟶ z₂)
    (ab : x₀ ⟶ x₂) (dv : x₂ ⟶ z₂)
    (hab : ab = a ≫ b) (hdv : dv = d ≫ v) (hγ : b ≫ d = e ≫ t) :
    ∃ H : ab ≫ dv = (a ≫ e) ≫ (t ≫ v),
      rectangleComparison a b d e t v ab dv hab hdv (eqToIso hγ) = eqToIso H := by
  let h₀ := congrArg₂ (fun j k => j ≫ k) hab hdv
  let h₁ := Bicategory.Strict.assoc a b (d ≫ v)
  let h₂ := congrArg (fun m => a ≫ m) (Bicategory.Strict.assoc b d v).symm
  let h₃ := congrArg (fun m => a ≫ (m ≫ v)) hγ
  let h₄ := congrArg (fun m => a ≫ m) (Bicategory.Strict.assoc e t v)
  let h₅ := (Bicategory.Strict.assoc a e (t ≫ v)).symm
  refine ⟨h₀.trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))), ?_⟩
  apply Iso.ext
  simp only [rectangleComparison, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans]

end CategoryTheory.Gray.CubicalData
