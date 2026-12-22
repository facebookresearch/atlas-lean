/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SymmetricCertificateCostProfileDecoder
public meta import CSLibExt.Complexity.BooleanFunctions.SymmetricCertificateCostProfileDecoder

open CertRun
#guard blocks 5 [1,1,1] == [4,4,4,4,4,4]
#guard blocks 5 [2,0,1] == [3,3,3,5,4,4]
