/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.SubsequenceHeadBuckets
public meta import MathlibExt.Combinatorics.Words.SubsequenceHeadBuckets

open SubseqBuckets
#guard (tally [0,1,0]).1 == 7
#guard (tally [0,0,0,0]).1 == 5
#guard (tally [0,1,2,3]).1 == 16
