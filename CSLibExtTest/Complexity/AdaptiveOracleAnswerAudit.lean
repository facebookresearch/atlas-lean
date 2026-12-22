/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.AdaptiveOracleAnswerAudit
public meta import CSLibExt.Complexity.AdaptiveOracleAnswerAudit

open OracleAudit StatMech.OSSS
private def test (q w : Bool) := q && w
private def tree : DecisionTree Bool := .node false (.leaf false) (.node true (.leaf true) (.leaf false))
#guard replay test tree [none,some true] == some [false]
#guard replay test tree [none] == none
#guard replay test tree [some true] == none
