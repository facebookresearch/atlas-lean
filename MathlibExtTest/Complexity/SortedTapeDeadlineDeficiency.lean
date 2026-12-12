/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SortedTapeDeadlineDeficiency
public meta import MathlibExt.Complexity.SortedTapeDeadlineDeficiency

open TapeCutoff
private def runTime (i : Fin 3) := [3,3,5][i.val]'(by simp)
private def limit (i : Fin 3) := [1,3,4][i.val]'(by simp)
#guard late runTime limit (Equiv.refl _) == 2
#guard cdf limit 1 - cdf runTime 1 == 1
#guard late runTime limit (Equiv.swap 0 2) == 1
example : late (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (Equiv.refl _) = 0 := by decide
