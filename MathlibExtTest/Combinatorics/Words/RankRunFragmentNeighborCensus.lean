/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.RankRunFragmentNeighborCensus
public meta import MathlibExt.Combinatorics.Words.RankRunFragmentNeighborCensus

import Mathlib.Tactic
open RankFragments Finset
private def old : Finset (List ℕ) := {[0],[1]}
example : (menu old old true).card=2 := by decide
example : (menu old (old.filter (fun w => w.getLast?=some 0)) true).card=1 := by decide
example : grow 2 old [0] [1] = {[0,2,1]} := by decide
example : score [(true,true),(false,false),(false,false)] (fun F =>
    if F.card=1 then (F.filter (fun w => [0,2] <:+: w)).card else 0)=1 := by decide
