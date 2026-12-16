/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupNotLeftInvariantMean
import Mathlib.GroupTheory.FreeGroup.Reduce

open MetaMathlibExt

namespace MathlibExtTest

example : ¬ Nonempty (LeftInvariantMean (FreeGroup (Fin 2))) :=
  not_nonempty_leftInvariantMean_freeGroup_rank_two

-- Prepending the first generator cancels the leading inverse, leaving the next letter.
example : (FreeGroup.mk [((0 : Fin 2), true)] * FreeGroup.mk [(0, false), (1, true)]).toWord =
    [(1, true)] := by
  rw [FreeGroup.toWord_mk_mul_eq]
  decide

-- An inverse of the *other* generator does not cancel.
example : (FreeGroup.mk [((0 : Fin 2), true)] * FreeGroup.mk [(1, false)]).toWord =
    [(0, true), (1, false)] := by
  rw [FreeGroup.toWord_mk_mul_eq]
  decide

-- The two translates of a negative first letter differ at the second letter,
-- not the first. The repeated positive letter in the second translate survives.
example : (FreeGroup.of (1 : Fin 2) * FreeGroup.mk [(0, false)]).toWord =
    [(1, true), (0, false)] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  decide

example : (FreeGroup.of (1 : Fin 2) ^ 2 * FreeGroup.mk [(0, false)]).toWord =
    [(1, true), (1, true), (0, false)] := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of_pow, FreeGroup.toWord_mk,
    FreeGroup.reduce_singleton]
  decide

end MathlibExtTest
