/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MinimaxLoserDepth
import Mathlib.Tactic

open MathlibExt.GameTheory.MinimaxLoserDepth

example : margin (some (0, (0 : Fin 2))) (some (1, 1))=6 := by decide
