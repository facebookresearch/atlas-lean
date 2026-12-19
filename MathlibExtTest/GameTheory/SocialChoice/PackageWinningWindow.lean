/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PackageWinningWindow
import Mathlib.Tactic

open MathlibExt.GameTheory.PackageWinningWindow

example : gain 2 ({0, 1} : Finset (Fin 3)) 0=1 / 2 := by norm_num [gain]
