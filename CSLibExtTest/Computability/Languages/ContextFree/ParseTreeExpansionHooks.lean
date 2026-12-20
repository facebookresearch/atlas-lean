/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.ParseTreeExpansionHooks
public meta import CSLibExt.Computability.Languages.ContextFree.ParseTreeExpansionHooks

open ParseHooks
private def tip : BinaryTree Unit := .node () .nil .nil
#guard (BinaryTree.node () tip tip).numNodes == 3
#guard hooks (.node () tip tip) == 3
example : Nat.card (Schedule (.node () tip tip)) = 2 := by rw [(count _).2]; decide
