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

public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Bundled

/-!
# Singleton instances for the universe-polymorphic Gray terminal bicategory

The object, one-cell and two-cell universes remain independent. These
instances record that the objects, the one-cells between any two objects,
and the two-cells between any two one-cells are singletons.
-/

@[expose] public section

namespace CategoryTheory.GrayMonoidal.Gray

open CategoryTheory Category Bicategory

universe wT vT uT

/-- The original terminal source has one object. -/
instance terminalSubsingleton : Subsingleton Terminal.{uT} :=
  ⟨fun a b => by cases a; cases b; rfl⟩

/-- Its original one-cell type is a singleton at its independent universe. -/
instance terminalHomSubsingleton : Subsingleton TerminalHom.{vT} :=
  ⟨fun f g => by cases f; cases g; rfl⟩

/-- The full source one-cell family satisfies the canonical singleton interface. -/
instance terminalHomFamilySubsingleton :
    let S : Bicategory.{0, vT} Terminal.{uT} := inferInstance
    ∀ (a b : Terminal.{uT}), Subsingleton (@Quiver.Hom _ S.toQuiver a b) :=
  fun _ _ => ⟨fun f g => by cases f; cases g; rfl⟩

/-- Its native two-cell family retains the original source universe. -/
instance terminalHom₂FamilySubsingleton :
    let S : Bicategory.{wT, vT} Terminal.{uT} := inferInstance
    ∀ (a b : Terminal.{uT}) (f g : @Quiver.Hom _ S.toQuiver a b),
      Subsingleton (@Quiver.Hom _ (S.homCategory a b).toQuiver f g) :=
  fun _ _ _ _ => ⟨fun η θ => by cases η; cases θ; rfl⟩

end CategoryTheory.GrayMonoidal.Gray
