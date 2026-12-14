/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProjectiveCycleCountsForSwappedSquaring

import Mathlib

open MetaMathlibExt

example : 73 * 73 + 73 + 1 = 5403 :=
  projective_cycle_counts_for_swapped_squaring.2.2.2.2.2.2 (2 : Fin 3)
