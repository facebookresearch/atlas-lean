/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.SamplePrefixOutputNormalization
public meta import CSLibExt.Computability.Languages.SamplePrefixOutputNormalization

open StreamPrefix
private def D : Finset (List Bool) := {[],[false]}
private def out (s : List Bool) := if s=[] then [true,true] else [true,false]
example : Safe D out [] [true] := by unfold Safe live; decide
example : ¬Safe D out [] [true,true] := by unfold Safe live; decide
example : Safe D out [false] [true,false] := by unfold Safe live; decide
