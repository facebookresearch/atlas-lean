/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RejectedCustomerFeeNeutrality
import Mathlib.Tactic

open MathlibExt.GameTheory.RejectedCustomerFeeNeutrality

example : quote 0 (1 / 2) (1 / 2)=quote 1 (1 / 2) (1 / 2) := by norm_num [quote]
