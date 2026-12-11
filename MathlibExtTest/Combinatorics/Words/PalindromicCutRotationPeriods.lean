/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PalindromicCutRotationPeriods
public meta import MathlibExt.Combinatorics.Words.PalindromicCutRotationPeriods

open MirrorCuts
example : Good [false,true,false,true] 1 := by constructor <;> rfl
example : [false,true,false,true].rotate 3=[false,true,false,true].reverse := by decide
example : ¬Good [false,true,false,true] 2 := by intro h; cases h.1
