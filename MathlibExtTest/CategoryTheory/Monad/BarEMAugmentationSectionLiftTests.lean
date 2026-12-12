/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMAugmentationSectionLift
import Mathlib.CategoryTheory.Monad.Types

/-!
For the option algebra pointed at `false`, the two sides of the algebra square
for the chosen bar section differ on `none`. For the identity monad the actual
bar section on `Bool` is an algebra map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarEMAugmentationSectionLiftTests

local notation "Δ₀" => op (SimplexCategory.mk 0)

private abbrev O : CategoryTheory.Monad (Type) := ofTypeMonad Option

private def pointed : O.Algebra where
  A := Bool
  a := ↾fun o ↦ o.getD false
  unit := by ext x; rfl
  assoc := by
    ext o
    rcases o with _ | _ | x <;> rfl

private abbrev optZero := (emEvaluatedAugmented pointed).left.obj Δ₀
private abbrev optAug : optZero ⟶ pointed := (emEvaluatedAugmented pointed).hom.app Δ₀
private abbrev optSection : Bool ⟶ Option Bool := (emExtra pointed).s'

private theorem optSection_eq : optSection = O.η.app Bool := emExtra_s' pointed

private theorem opt_action_then_section : (pointed.a ≫ optSection) none = some false :=
  congrArg (fun f : Bool ⟶ Option Bool ↦ f false) optSection_eq

private theorem opt_section_then_free_action :
    (O.toFunctor.map optSection ≫ optZero.a) none = none :=
  congrArg (fun f : Bool ⟶ Option Bool ↦ (O.toFunctor.map f ≫ optZero.a) none) optSection_eq

example : O.forget.map optAug (optSection (true : Bool)) = true := by
  have haug : O.forget.map optAug = pointed.a :=
    (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
      O.forget (emEvaluatedAugmented pointed) 0).symm.trans (emLiteralAugmented_hom_zero pointed)
  exact (congrArg (fun f : Option Bool ⟶ Bool ↦ f (optSection true)) haug).trans
    (congrArg (fun f : Bool ⟶ Option Bool ↦ pointed.a (f true)) optSection_eq)

/-- On the original free algebra square, `none` maps to `some false` on one path and
`none` on the other. The failure is independent of the isomorphism criterion. -/
example : ¬ ∃ s : pointed ⟶ optZero, O.forget.map s = optSection := by
  rintro ⟨s, hs⟩
  have hf : s.f = optSection := hs
  have h : O.toFunctor.map s.f ≫ optZero.a = pointed.a ≫ s.f := s.h
  rw [hf] at h
  have hn := congrArg (fun f : Option Bool ⟶ Option Bool ↦ f none) h
  erw [opt_action_then_section, opt_section_then_free_action] at hn
  cases hn

private abbrev identity : CategoryTheory.Monad (Type) := CategoryTheory.Monad.id (Type)

private def boolAlg : identity.Algebra where
  A := Bool
  a := 𝟙 Bool
  unit := rfl
  assoc := rfl

private abbrev idZero := (emEvaluatedAugmented boolAlg).left.obj Δ₀
private abbrev idAug : idZero ⟶ boolAlg := (emEvaluatedAugmented boolAlg).hom.app Δ₀

private def idSection : boolAlg ⟶ idZero where
  f := 𝟙 Bool
  h := rfl

/-- The explicit identity algebra map is the actual chosen carrier section. -/
private theorem idSection_forget : identity.forget.map idSection = (emExtra boolAlg).s' := by
  erw [emExtra_s']
  rfl

example : identity.forget.map idSection (true : Bool) = true ∧
    identity.forget.map idAug (false : Bool) = false := by
  constructor
  · rfl
  · change (emLiteralAugmented boolAlg).hom.app Δ₀ (false : Bool) = false
    rw [emLiteralAugmented_hom_zero]
    rfl

example : identity.forget.map (idAug ≫ idSection) (true : Bool) = true ∧
    identity.forget.map (idSection ≫ idAug) (false : Bool) = false := by
  have h : identity.forget.map idAug = boolAlg.a := emLiteralAugmented_hom_zero boolAlg
  rw [Functor.map_comp, Functor.map_comp, h]
  exact ⟨rfl, rfl⟩

example : ∃! s : boolAlg ⟶ idZero, identity.forget.map s = (emExtra boolAlg).s' := by
  refine ⟨idSection, idSection_forget, ?_⟩
  intro s hs
  exact identity.forget.map_injective (hs.trans idSection_forget.symm)

/-- The lift supplied by the criterion is the explicit section, and both inverse laws hold
for the actual augmentation at degree zero. -/
example : ∃ s : boolAlg ⟶ idZero, s = idSection ∧
    s ≫ idAug = 𝟙 boolAlg ∧ idAug ≫ s = 𝟙 idZero := by
  have hIso : IsIso boolAlg.a := by
    change IsIso (𝟙 Bool)
    infer_instance
  obtain ⟨s, hs, hu⟩ := (emExtra_existsUnique_lift_iff_isIso boolAlg).mpr hIso
  have he : s = idSection := (hu idSection idSection_forget).symm
  obtain ⟨hleft, hright⟩ := emExtra_lift_inverse boolAlg s hs
  exact ⟨s, he, hleft, hright⟩

#print axioms emExtra_lift_inverse
#print axioms emExtra_existsUnique_lift_iff_isIso

end BarEMAugmentationSectionLiftTests
