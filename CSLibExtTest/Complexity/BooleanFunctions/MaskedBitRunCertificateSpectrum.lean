/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.MaskedBitRunCertificateSpectrum
public meta import CSLibExt.Complexity.BooleanFunctions.MaskedBitRunCertificateSpectrum

open RunProbe
#guard bounds false [(2,true),(1,false)] == (2,1)
#guard switches false [true,false,true,false] == 4
#guard bounds false [(0,true),(0,false)] == (2,0)
