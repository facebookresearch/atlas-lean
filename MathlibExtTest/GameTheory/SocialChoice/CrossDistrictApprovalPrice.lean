/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CrossDistrictApprovalPrice
import Mathlib.Tactic

open MathlibExt.GameTheory.CrossDistrictApprovalPrice

example : score 7 7 5=23 := by decide
