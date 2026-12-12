/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.ClampedHeadMotionNormalForm
public meta import CSLibExt.Computability.Machines.ClampedHeadMotionNormalForm

open ClampedMotion
#guard normal [true,false] == (0,0)
#guard normal [false,true] == (1,1)
#guard run [false,true] 0 == 1
#guard run [false,true] 9 == 9
