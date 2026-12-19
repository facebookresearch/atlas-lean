/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RotationCutPatternExposure
public meta import MathlibExt.Combinatorics.Words.RotationCutPatternExposure

open CutPattern
private def text (i : Fin 4) := decide (i.val=0)
private def pat (i : Fin 2) := decide (i.val=1)
#guard hit text pat 3 == 1
#guard exposed text pat 0 == 0
#guard exposed text pat 1 == 1
#guard exposed text (fun i : Fin 4 => text i) 0 == 1
#guard exposed text (fun i : Fin 4 => text i) 1 == 0
