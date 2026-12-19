/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SharedTransferGuarantee
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedTransferGuarantee

example : relative 3 1 0=3 / 4 := by norm_num [relative]
