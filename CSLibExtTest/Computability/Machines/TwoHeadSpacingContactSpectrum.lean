/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TwoHeadSpacingContactSpectrum
public meta import CSLibExt.Computability.Machines.TwoHeadSpacingContactSpectrum

open HeadContact
#guard contacts 0 [(true,false),(true,true),(false,true)] == ([0,2,2,0],[1,1])
#guard bounds 0 [(false,true),(false,true),(true,false)] == (-2,0)
#guard contacts 0 [] == ([0],[])
