/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.PendantUnfolding

open DAGUnfolding

-- An unordered fork with two identical leaves still has two children.
example (l : ℕ) (s : Shape ℕ) : ((unorderedNode l {s, s}).children).card = 2 := by simp

-- The length-zero path occurs even at an isolated labelled vertex.
example {V L : Type*} (G : Branching V L) (v : V) : (G.unfold v).Below (G.unfold v) := .refl
