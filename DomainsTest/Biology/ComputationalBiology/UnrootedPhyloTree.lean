/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.UnrootedPhyloTree

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

-- The underlying graph of an unrooted phylogenetic tree is a tree.
example {X : Type} (T : UnrootedPhyloTree X) : T.G.IsTree :=
  T.isTree

-- Every labelled vertex is a leaf.
example {X : Type} (T : UnrootedPhyloTree X) (x : X) : T.G.degree (T.label x) = 1 :=
  (T.degree_eq_one_iff _).2 ⟨x, rfl⟩
