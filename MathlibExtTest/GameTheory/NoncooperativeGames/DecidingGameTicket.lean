/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.DecidingGameTicket
import Mathlib.Tactic

open MathlibExt.GameTheory.DecidingGameTicket

example : (book (1 / 2) (3 / 4) (1 / 8) 2 1).2.2=5 / 16 := by
  rw [book.eq_3, book.eq_3, book.eq_1, book.eq_2, book.eq_2]; norm_num
