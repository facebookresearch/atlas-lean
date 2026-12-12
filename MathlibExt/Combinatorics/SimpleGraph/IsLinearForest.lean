/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Linear forests in finite simple graphs -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

open Classical in
/-- `H` is a linear forest: acyclic, and every vertex has degree at most `2`, so that every
connected component is a path. -/
def IsLinearForest {V : Type*} [Fintype V] (H : SimpleGraph V) : Prop :=
  H.IsAcyclic ∧ ∀ v, H.degree v ≤ 2

end MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition
