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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical
public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Terminal

/-!
# The whole terminal-source strict-functor uniqueness property

Two strict functors from the terminal source with the same prescribed
object map are equal as whole values. The terminal source and the target
have independent universe levels.
-/

@[expose] public section

namespace CategoryTheory.Gray.StrictFunctor

open Bicategory CategoryTheory.GrayMonoidal

universe xC wC vC xT wT vT

variable {C : Type vC} [Bicategory.{xC, wC} C]

/-- A strict functor from the original terminal source is completely
determined by its prescribed object map. Source and target universes are independent. -/
theorem terminal_ext {obj : Gray.Terminal.{vT} → C}
    (F G : letI := (Gray.unit.{xT, wT, vT}).bicategory
      StrictFunctor Gray.Terminal.{vT} C obj) : F = G := by
  obtain ⟨mF, m₂F, idF, _, id₂F, _, _, _⟩ := F
  obtain ⟨mG, m₂G, idG, _, id₂G, _, _, _⟩ := G
  have hm : @mF = @mG := by
    funext a a' f
    cases a
    cases a'
    cases f
    exact (idF ⟨⟩).trans (idG ⟨⟩).symm
  subst hm
  have hm₂ : @m₂F = @m₂G := by
    funext a a' f g η
    cases a
    cases a'
    cases f
    cases g
    cases η
    exact (id₂F ⟨⟩).trans (id₂G ⟨⟩).symm
  subst hm₂
  rfl

end CategoryTheory.Gray.StrictFunctor
