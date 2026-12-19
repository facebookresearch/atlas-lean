/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CompressedWordPrefixRank
public meta import CSLibExt.Computability.Machines.CompressedWordPrefixRank

open WordDirectory
private def ops : List (Rule Bool) := [.lit true,.lit false,.cat 0 1,.cat 0 0,.cat 0 0]
#guard (((ops.foldl (build true) [])[0]!).2.2 5) == 2
#guard (((ops.foldl (build true) [])[0]!).2.2 99) == 4
