/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TwoWriterShuffleFinalCensus
public meta import CSLibExt.Computability.Machines.TwoWriterShuffleFinalCensus

open MergeWrites
#guard ways (fun _ : Nat => false) (fun _ => true) [(0,true)] [(0,false)] {0} == 1
#guard ways (fun _ : Nat => false) (fun _ => true) [(0,true)] [(0,true)] {0} == 2
#guard ways (fun _ : Nat => false) (fun _ => true) [] [] {0} == 0
