/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedTripletRotationRepairMargin
public meta import CSLibExt.Computability.Languages.OrderedTripletRotationRepairMargin

open TripletTurn Tree
#guard leftPair (fork 1 (fork 0 leaf leaf) leaf) 0 1 2 &&
  !leftPair (fork 0 leaf (fork 1 leaf leaf)) 0 1 2
private def t := fork 1 (fork 0 leaf leaf) leaf
private def u := fork 0 leaf (fork 1 leaf leaf)
example : Relation.ReflTransGen (fun a b => rotate a b ∧ valid b 0 2 ∧
    ∀ i j k, i < j → j < k → leftPair a i j k = leftPair u i j k →
      leftPair b i j k = leftPair u i j k) t u := by
  apply connect <;> simp [t,u,valid]
