/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SeedTreeOverlapTableCount
public meta import MathlibExt.Complexity.SeedTreeOverlapTableCount

open SeedTree Spec
private def s := node 2 2 (node 2 1 empty empty) (node 1 0 empty empty)
#guard ways 4 s 4 == 48
#guard ways 3 (node 1 2 empty empty) 2 == 0
private def tiny := node 1 1 (node 1 0 empty empty) (node 1 0 empty empty)
example : let _ := domain 2 tiny
          (Finset.univ.filter (fun x : Table 2 tiny => fits tiny Finset.univ x=true)).card=2 := by
  exact (census 2 tiny Finset.univ).1.trans (by decide)
#guard ways 0 (node 0 0 empty empty) 0 == 1
