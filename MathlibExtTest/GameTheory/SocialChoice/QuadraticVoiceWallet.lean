/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuadraticVoiceWallet
import Mathlib.Tactic

open MathlibExt.GameTheory.QuadraticVoiceWallet

example : Funds 2 1 (fun _ => 2) 1 (fun _ _ => 1) := by norm_num [Funds, Finset.sum_range_succ]
