/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.MajorityClinchTimeCensus
public meta import MathlibExt.Complexity.MajorityClinchTimeCensus

open VoteClinch
#guard prefixes true 2 1 == [[true,true,false],[true,false,true],[false,true,true]]
#guard ((prefixes true 2 1).flatMap (fun u => (tails 1).map (fun v => u++true::v))).length == 6
