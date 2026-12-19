/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.SuffixThresholdResidualCensus
public meta import CSLibExt.Computability.Automata.SuffixThresholdResidualCensus

open QuotaSuffix
#guard key 2 2 (fun i => i%2=0) == [true,false,true]
#guard key 2 2 (fun _ => false) == [false,false]
#guard key 0 3 (fun _ => true) == []
