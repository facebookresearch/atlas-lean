/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoWallTapeReflectionKernel
public meta import CSLibExt.Computability.Machines.TwoWallTapeReflectionKernel

open StripBridge
#guard strip 2 0 4 0 == 2
#guard ringCount 8 4 0 - ringCount 8 4 2 == 2
#guard strip 0 0 2 0 == 0
