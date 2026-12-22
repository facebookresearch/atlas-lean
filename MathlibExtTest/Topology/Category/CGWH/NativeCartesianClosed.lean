/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.CGWH.CartesianClosed

/-!
# Native CGWH tensor and mapping-space clients

The generated mapping carrier evaluates a curried native map at the original
paired tensor point. The complete native adjunct is invertible and retains
arbitrary maps of both variables, without a source model assumption.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory MonoidalCategory Topology CGWH
open scoped MonoidalClosed

example {A Y B : CGWH.{u, v}} (f : A ⊗ Y ⟶ B) (a : A) (y : Y) :
    internalHomToRawGenerated A B (MonoidalClosed.curry f y) a = f (tensorMk a y) := by
  change (WithGeneratedByTopology.equiv
    (X := CompactlyGenerated.compactHausProbes.{u})
    (Y := ContinuousMapGeneratedBy CompactlyGenerated.compactHausProbes.{u} A B)
    (MonoidalClosed.curry f y) :
      ContinuousMapGeneratedBy CompactlyGenerated.compactHausProbes.{u} A B) a = _
  have h := internalHom_curry_apply f (tensorMk a y)
  simpa only [tensorMk_fst, tensorMk_snd] using h

example (A Y B : CGWH.{u, v}) (g : Y ⟶ internalHom A B) :
    (internalHomAdjunction A).homEquiv Y B
      (((internalHomAdjunction A).homEquiv Y B).symm g) = g :=
  Equiv.apply_symm_apply _ g

example {A Y Y' B B' : CGWH.{u, v}} (a : Y ⟶ Y') (b : B ⟶ B')
    (f : A ⊗ Y' ⟶ B) :
    (internalHomAdjunction A).homEquiv Y B' ((A ◁ a) ≫ f ≫ b) =
      a ≫ (internalHomAdjunction A).homEquiv Y' B f ≫ (internalHomFunctor A).map b := by
  change (internalHomAdjunction A).homEquiv Y B' ((tensorLeft A).map a ≫ f ≫ b) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
