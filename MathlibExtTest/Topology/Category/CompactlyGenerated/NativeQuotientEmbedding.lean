/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.CompactlyGenerated.QuotientProduct
public import MathlibExt.Topology.Category.CompactlyGenerated.ClosedEmbeddingProduct
public import MathlibExt.Topology.Category.CompactlyGenerated.Colimits

/-!
# Iterated native quotient and closed-embedding clients

The selected compactly generated tensor preserves quotient maps and closed
embeddings through two successive tensor factors. The internal-Hom comparison
and complete adjunct retain the original continuous-map carriers.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CompactlyGenerated Topology

example {A A' B B' C C' : CompactlyGenerated.{u, v}}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (hf : IsQuotientMap (ConcreteCategory.hom f))
    (hg : IsQuotientMap (ConcreteCategory.hom g))
    (hh : IsQuotientMap (ConcreteCategory.hom h)) :
    IsQuotientMap (ConcreteCategory.hom ((f ⊗ₘ g) ⊗ₘ h)) :=
  prodQuotientMap _ _ (prodQuotientMap f g hf hg) hh

example {A A' B B' C C' : CompactlyGenerated.{u, v}}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (hf : IsClosedEmbedding (ConcreteCategory.hom f))
    (hg : IsClosedEmbedding (ConcreteCategory.hom g))
    (hh : IsClosedEmbedding (ConcreteCategory.hom h)) :
    IsClosedEmbedding (ConcreteCategory.hom ((f ⊗ₘ g) ⊗ₘ h)) :=
  isClosedEmbedding_prodMap _ _ (isClosedEmbedding_prodMap f g hf hg) hh

example {A B C : CompactlyGenerated.{u, v}} (f : A ⊗ B ⟶ C) :
    uncurry (curry f) = f :=
  Equiv.symm_apply_apply _ f

example (A B : CompactlyGenerated.{u, v}) (f : (internalHom A).obj B) :
    internalHomToCompactOpen A B f = f :=
  internalHomToCompactOpen_apply A B f
