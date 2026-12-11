/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ReliabilityLayerPivotalFlux
public meta import MathlibExt.Complexity.ReliabilityLayerPivotalFlux

open PivotalFlux
#guard flux (Finset.range 3) (fun s => decide (2≤s.card)) 1 == 6
#guard flux (Finset.range 3) (fun s => decide (2≤s.card)) 0 == 0
#guard flux (Finset.range 2) (fun s => decide (0∈s)) 1 == 1
