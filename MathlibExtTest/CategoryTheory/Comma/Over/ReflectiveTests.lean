/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Comma.Over.Reflective

/-!
# Consumers of generic reflective slices

The two categories have independent object and morphism universes. These
consumers do not assume that either category has limits.
-/

noncomputable section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace MathlibExtTest.CategoryTheory.Comma.Over.ReflectiveTests

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

example (i : D ⥤ C) [Reflective i] (X : D) (Y : Over (i.obj X)) (Z : Over X) :
    ((reflector (Over.post (X := X) i)).obj Y ⟶ Z) ≃
      (Y ⟶ (Over.post i).obj Z) :=
  (reflectorAdjunction (Over.post (X := X) i)).homEquiv Y Z

example (i : D ⥤ C) [Reflective i] [Limits.PreservesFiniteLimits (reflector i)] (X : D) :
    Limits.PreservesFiniteLimits (reflector (Over.post (X := X) i)) := inferInstance

end MathlibExtTest.CategoryTheory.Comma.Over.ReflectiveTests
