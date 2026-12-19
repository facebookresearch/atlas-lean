/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SingletonAdSlotLedger
import Mathlib.Tactic

open MathlibExt.GameTheory.SingletonAdSlotLedger

example : (obs 2 3 0 0 (fun _ => 1 / 3) (fun _ => 0)).2.1 1=2 / 3 := by norm_num [obs]
