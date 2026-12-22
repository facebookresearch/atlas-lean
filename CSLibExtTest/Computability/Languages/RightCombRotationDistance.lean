/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RightCombRotationDistance
public meta import CSLibExt.Computability.Languages.RightCombRotationDistance

open CombRotation Tree
private def s := fork (fork (leaf 0) (fork (leaf 1) (leaf 2))) (leaf 3)
#guard profile s == (3,1)
example : ∃ t,Normal t ∧ Path 2 s t := (distance s).2.1
example : ¬∃ t,Normal t ∧ Path 1 s t := by
  intro h; have le := (distance s).2.2 h; change 2≤1 at le; omega
