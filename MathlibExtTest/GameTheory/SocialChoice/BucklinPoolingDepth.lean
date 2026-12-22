/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BucklinPoolingDepth
import Mathlib.Tactic

open MathlibExt.GameTheory.BucklinPoolingDepth

example : count 2 1 2 1=15 ∧ count 2 1 2 0=14 := by decide
