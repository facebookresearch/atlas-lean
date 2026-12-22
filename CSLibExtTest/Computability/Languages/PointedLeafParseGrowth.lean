/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PointedLeafParseGrowth
public meta import CSLibExt.Computability.Languages.PointedLeafParseGrowth

open PointGrow BinaryTree
private def twig := node () nil nil
#guard (sites (fun _ => true) twig).card == 3
example : grow ((true,nil),[])=twig := rfl
example : grow ((false,nil),[])=twig := rfl
example : Nat.card {h : Frame × List Frame // grow h=twig}=2 :=
  (fibers nil twig (by decide)).2.2.1
