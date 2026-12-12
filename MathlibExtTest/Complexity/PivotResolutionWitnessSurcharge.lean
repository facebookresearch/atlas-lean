/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PivotResolutionWitnessSurcharge
public meta import MathlibExt.Complexity.PivotResolutionWitnessSurcharge

open PivotElim
private def no (_ : Unit) := false
private def yes (_ : Unit) := true
#guard !(projected yes [no] [no] ())
#guard projected yes [no] [] () && holds yes [no] [] () true && !(holds yes [no] [] () false)
#guard (holds yes [yes] [yes] () false) && (holds yes [yes] [yes] () true)
