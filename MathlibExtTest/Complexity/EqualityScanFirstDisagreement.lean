/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.EqualityScanFirstDisagreement
public meta import MathlibExt.Complexity.EqualityScanFirstDisagreement

open DisagreementScan
#guard orders 2 1 == [[false,false,true],[false,true,false],[true,false,false]]
#guard ((orders 2 1).map probes).sum == 6
#guard probes [false,false,false] == 3
