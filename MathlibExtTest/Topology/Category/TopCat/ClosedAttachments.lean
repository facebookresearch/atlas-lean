/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Category.TopCat.Embedding.ClosedT1EmbeddingCoproducts

open CategoryTheory Limits Topology

universe u v

-- Disjoint unions retain both closed embedding and complement separation.
example {I : Type u} {A B : I → Type v}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (f : ∀ i, A i → B i) (hf : ∀ i, IsClosedT1Embedding (f i)) :
    IsClosedT1Embedding (Sigma.map (fun i : I => i) f) :=
  IsClosedT1Embedding.sigmaMap hf

-- A full pushout square carries the closed T1 embedding to its opposite leg.
example {W X Y Z : TopCat.{u}} (i : W ⟶ X) (a : W ⟶ Y)
    (b : X ⟶ Z) (j : Y ⟶ Z) (sq : IsPushout i a b j)
    (hi : IsClosedT1Embedding i.hom) : IsClosedT1Embedding j.hom :=
  TopCat.isClosedT1Embedding_of_isPushout sq hi

-- The actual endpoint arrow of a transfinite closed attachment is closed T1.
example {J : Type u} [LinearOrder J] [OrderBot J] [WellFoundedLT J] [SuccOrder J]
    {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : TopCat.closedT1Embeddings.TransfiniteCompositionOfShape J f) :
    IsClosedT1Embedding f.hom :=
  TopCat.isClosedT1Embedding_of_transfiniteCompositionOfShape hf
