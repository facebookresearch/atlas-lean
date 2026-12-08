/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.ReflectsPullbackIsomorphisms

/-!
# Consumers of isomorphism reflection from chosen pullbacks

The first consumer has no global pullback hypothesis and retains an arbitrary chosen vertex.
The second supplies the conservative base change from Mathlib's identity comparison, instead
of assuming that instance.
-/

noncomputable section

universe v u

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {P X Y Z : C}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

example (h : IsPullback fst snd f g) [HasPullbacksAlong f]
    [(Over.pullback f).ReflectsIsomorphisms] [IsIso fst] : IsIso g :=
  h.isIso_right_of_reflectsIsomorphisms

example {fst : P ⟶ Z} (h : IsPullback fst snd (𝟙 Z) g)
    [HasPullbacksAlong (𝟙 Z)] [IsIso fst] : IsIso g := by
  have : (Over.pullback (𝟙 Z)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (Over.pullbackId.symm)
  exact h.isIso_right_of_reflectsIsomorphisms

#print axioms IsPullback.isIso_right_of_reflectsIsomorphisms
