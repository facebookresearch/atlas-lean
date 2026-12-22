/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AsymmetricAllPay
import Mathlib.Tactic

open MathlibExt.GameTheory.AsymmetricAllPay

example : win 2 (1 / 2) (1 / 3) 0=1 / 6 := by norm_num [win, Real.volume_real_Ioo]
