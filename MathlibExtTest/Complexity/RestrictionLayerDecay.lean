/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RestrictionLayerDecay
public meta import MathlibExt.Complexity.RestrictionLayerDecay

open LayerDecay
#guard layer 5 0 == 1
#guard layer 5 3 == 80
#guard layer 5 5 == 32
#guard layer 5 6 == 0
example := tail 5 4 1 3 (by decide)
example := decay 8 6 2
