/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SzekeresGreedyTernary

example : ¬ Nat.TernaryZeroOne 5 := fun h ↦ (by decide : ¬5 / 3 ^ 0 % 3 < 2) (h 0)
