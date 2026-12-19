/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.SpecialistProjectBargain
import Mathlib.Tactic

open MathlibExt.GameTheory.SpecialistProjectBargain

example : project true (1 / 4)=(15 / 16, 1 / 4) := by norm_num [project]
