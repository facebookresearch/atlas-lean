/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BalancedTreesMAST

@[expose] public section

open Phylogenetics.BalancedMAST

example {X : Type} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g) (x : X) :
    Agrees S T {x} := by
  intro a ha b hb c _ hab
  simp only [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim
