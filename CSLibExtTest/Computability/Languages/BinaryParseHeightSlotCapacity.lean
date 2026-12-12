/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryParseHeightSlotCapacity
public meta import CSLibExt.Computability.Languages.BinaryParseHeightSlotCapacity

open ParseCapacity
#guard cap 4 2 == 5
#guard cap 4 3 == 11
#guard cap 4 5 == 16
#guard cap 0 0 == 0
