/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ConvexColoringsShared

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted

-- A single leaf carries exactly its own label.
example (a : ℕ) : leafFinset (PlaneTree.leaf a) = {a} := rfl

-- The two leaves of a cherry carry both labels.
example (a b : ℕ) : leafFinset (PlaneTree.node (.leaf a) (.leaf b)) = {a} ∪ {b} := rfl

-- The root of a cherry is adjacent to the root of its left subtree.
example (a b : ℕ) :
    Adj (PlaneTree.node (.leaf a) (.leaf b)) (rootOf _) (.inr (.inl (rootOf (.leaf a)))) :=
  rfl

-- A single leaf has no adjacent vertices.
example (a : ℕ) (u v : Vert (PlaneTree.leaf a)) : ¬ Adj (PlaneTree.leaf a) u v := id
