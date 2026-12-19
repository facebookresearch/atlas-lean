/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.HeightLayerGrammarMultiplicity
public meta import CSLibExt.Computability.Languages.HeightLayerGrammarMultiplicity

open HeightCounts
private def rr (_ : Unit) := [((),())]
#guard bounded (fun _ => 1) rr 2 () 2 == 0
#guard bounded (fun _ => 1) rr 3 () 2 == 2
#guard bounded (fun _ => 1) rr 4 () 3 == 5
