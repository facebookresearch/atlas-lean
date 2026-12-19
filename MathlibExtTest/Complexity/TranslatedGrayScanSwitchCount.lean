/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.TranslatedGrayScanSwitchCount
public meta import MathlibExt.Complexity.TranslatedGrayScanSwitchCount

open SeedFlip
private def f (x : Bool → Bool) := x true
#guard (visits (fun _ => false) (gray [false,true])).length == 4
#guard switches f (fun _ => false) (gray [false,true]) == 2
#guard switches f (fun _ => false) (gray [true,false]) == 1
#guard switches f (fun _ => false) (gray ([] : List Bool)) == 0
