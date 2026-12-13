/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.LocalTwoTemplateDistanceActivation
public meta import CSLibExt.Complexity.BooleanFunctions.LocalTwoTemplateDistanceActivation

import Mathlib.Tactic
open NearPair Finset
private def G : Finset Nat := {0,1,2}
example : (∀ Q : Finset Nat,Q.card≤2 → gain 2 G {3} Q=gain 2 G {4} Q) ∧
    gain 2 G {3} {0,1,3}≠gain 2 G {4} {0,1,3} := by
  constructor
  · exact (activation G {4} (by decide) 2 (by decide) (by decide)).2.2.2.2 {3}
      (by decide) (by decide)
  · decide
