/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PathConsensusCount
import Mathlib.Tactic

open MathlibExt.GameTheory.PathConsensusCount

example : (words 3).card=5 := by decide
