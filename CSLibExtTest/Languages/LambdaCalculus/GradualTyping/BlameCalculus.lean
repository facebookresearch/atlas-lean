/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.GradualTyping.BlameCalculus

public section

namespace Cslib.Languages.LambdaCalculus.BlameCalculusTest

open BlameCalculus

inductive Base where
  | int
  | bool

inductive Predicate : Base → Type
  | natural : Predicate .int

private def entails : Entailment Base Predicate := fun _ _ _ => True

private abbrev intTy : Ty Base Predicate := .base .int
private abbrev natTy : Ty Base Predicate := .refine .int .natural

example : Compatible intTy .dynamic :=
  .dynamicRight intTy

example : ¬ Compatible intTy (.arrow intTy intTy) := by
  intro h
  cases h

example : Subtype entails .ordinary (.arrow intTy natTy) (.arrow natTy intTy) :=
  .ordinaryArrow (.refineLeft (.refl .ordinary intTy)) (.refineLeft (.refl .ordinary intTy))

example : Subtype entails .naive (.arrow natTy natTy) (.arrow intTy intTy) :=
  .naiveArrow (.refineLeft (.refl .naive intTy)) (.refineLeft (.refl .naive intTy))

example : Subtype entails .positive (.arrow intTy natTy) (.arrow natTy intTy) :=
  .positiveArrow (.refineLeft (.refl .negative intTy)) (.refineLeft (.refl .positive intTy))

example : Subtype entails .negative (.arrow intTy natTy) (.arrow natTy intTy) :=
  .negativeArrow (.refineLeft (.refl .positive intTy)) (.refineLeft (.refl .negative intTy))

example : Subtype entails .negative intTy (.arrow natTy .dynamic) :=
  .negativeGround (.refl .negative intTy) (.base Base.int)

end Cslib.Languages.LambdaCalculus.BlameCalculusTest
