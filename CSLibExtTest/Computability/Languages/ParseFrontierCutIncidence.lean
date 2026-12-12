/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
public meta import CSLibExt.Computability.Languages.ParseFrontierCutIncidence

open TreeFrontier Shape
private def t := fork (fork leaf leaf) (fork leaf leaf)
#guard (cuts t).card == 5
#guard incidence t [false,true] == 2
#guard incidence t [false,false,true] == 0
