/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PairQueueTechnologyMirror
import Mathlib.Tactic

open MathlibExt.GameTheory.PairQueueTechnologyMirror

example : reachable 2 2 2 3 :=
  (critical 2 1 (by norm_num)).2.2.1
