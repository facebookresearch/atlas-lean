/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.KemenyTopPooling
import Mathlib.Tactic

open MathlibExt.GameTheory.KemenyTopPooling

example : agree [3, 0, 1, 2] [0, 3, 1, 2]=5 := by decide
