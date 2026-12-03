/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author : @toskua
-/
module

public import Mathlib.Topology.Category.TopPair

@[expose] public section

open CategoryTheory

universe u

namespace TopPair

/-- The embedding in a topological pair is a monomorphism. -/
instance (P : TopPair.{u}) : Mono P.map :=
  (TopCat.mono_iff_injective P.map).2 P.isEmbedding_map.injective

end TopPair
