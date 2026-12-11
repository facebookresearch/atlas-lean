/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveOracleAnswerAudit
public meta import MathlibExt.Complexity.AdaptiveOracleAnswerAudit

open OracleAudit
private def test (q w : Bool) := q && w
private def tree : Tree Bool := .ask false (.ask true (.leaf false) (.leaf true)) (.leaf false)
#guard replay test tree [none,some true] == some [false]
#guard replay test tree [none] == none
#guard replay test tree [some true] == none
