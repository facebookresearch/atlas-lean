/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.OutsourcedServiceSiting
import Mathlib.Tactic

open MathlibExt.GameTheory.OutsourcedServiceSiting

example : saving 2 (3 / 2)=1 / 2 ∧ saving 0 (3 / 2)=0 := by norm_num [saving]
