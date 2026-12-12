/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RightPalindromeCompletionSpectrum
public meta import MathlibExt.Combinatorics.Words.RightPalindromeCompletionSpectrum

open MirrorAppend
#guard finish [0,1,2,1] == [0]
#guard finish [0,1,2] == [1,0]
#guard finish [0,1,0] == []
