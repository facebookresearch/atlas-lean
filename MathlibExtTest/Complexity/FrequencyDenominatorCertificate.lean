/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FrequencyDenominatorCertificate
public meta import MathlibExt.Complexity.FrequencyDenominatorCertificate

open FrequencyDenominator
#guard candidates 34 100 4 == [(1,3)]
#guard candidates 50 100 5 == [(1,2)]
#guard candidates 1 2 1 == []
#guard candidates 0 17 8 == [(0,1)]
#guard candidates 2 0 8 == []
#guard !(check 2 5 8 0 0)
