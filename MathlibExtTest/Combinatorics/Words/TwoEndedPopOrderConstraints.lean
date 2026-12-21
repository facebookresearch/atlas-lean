/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TwoEndedPopOrderConstraints
public meta import MathlibExt.Combinatorics.Words.TwoEndedPopOrderConstraints

open DequeSide
#guard choices (fun _ _ : Nat => false) 0 [1,2] == 2
#guard choices (fun _ _ : Nat => true) 0 [1] == 0
