/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CommonPraiseReversal
import Mathlib.Tactic

open MathlibExt.GameTheory.CommonPraiseReversal

example : grade 2 1 1 0=1 ∧ grade 2 1 1 3=0 ∧ grade 2 1 1 4=2 := by decide
