/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.SharedSplitParseLeafCalibration
public meta import CSLibExt.Computability.Languages.SharedSplitParseLeafCalibration

open SharedFork
private def bad : Tree Unit := .fork () (.leaf (1/2)) (.fork () (.leaf 0) (.leaf (1/2)))
#guard mass bad == 1
#guard (evidence bad).card == 2
