/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BaldwinMixtureReentry
import Mathlib.Tactic

open MathlibExt.GameTheory.BaldwinMixtureReentry

example : margin 1 1 0 1=22 ∧ margin 1 1 0 2= -10 := by decide
