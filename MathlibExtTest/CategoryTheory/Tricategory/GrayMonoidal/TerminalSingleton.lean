/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Terminal
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Singleton.Normalization

/-!
# Direct Gray terminal singleton-source clients

These clients import the neutral terminal provider and generic source API.
The three source and three target universes are independent.
-/

open CategoryTheory CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wB vB uB

example : Subsingleton GrayMonoidal.Gray.Terminal.{uT} := inferInstance

example (a b : GrayMonoidal.Gray.Terminal.{uT}) :
    let S : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT} := inferInstance
    Subsingleton (@Quiver.Hom _ S.toQuiver a b) := by
  dsimp only
  infer_instance

example (a b : GrayMonoidal.Gray.Terminal.{uT}) :
    let S : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT} := inferInstance
    ∀ (f g : @Quiver.Hom _ S.toQuiver a b),
      Subsingleton (@Quiver.Hom _ (S.homCategory a b).toQuiver f g) := by
  dsimp only
  infer_instance

variable {B : Type uB} [Bicategory.{wB, vB} B]

example (F : @Pseudofunctor GrayMonoidal.Gray.Terminal.{uT}
    (inferInstance : Bicategory.{wT, vT} GrayMonoidal.Gray.Terminal.{uT})
    B inferInstance) :
    Bicategory.Equivalence F (Pseudofunctor.constant _ (F.obj ⟨⟩)) :=
  SingletonSource.normalizationEquivalence ⟨⟩ F
