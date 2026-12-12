/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OriginalLabelListRecovery
public meta import MathlibExt.Complexity.OriginalLabelListRecovery

open LabelRecovery
#guard (hits (fun _ : Nat => false) (Finset.range 5) (fun _ => {0,1})).card == 2
#guard (hits (fun i : Nat => i%2) (Finset.range 4) (fun y => {y})).card == 2
#guard (hits id (Finset.range 4) (fun y => {y})).card == 4
