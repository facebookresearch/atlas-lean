/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshButterflyCost
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : (Fin 5 → Bool) → ℤ) : (walshButterflies 5 f).2 = 160 :=
  (walsh_butterfly_cost 5 f).1
example (f : (Fin 0 → Bool) → ℤ) (s : Fin 0 → Bool) : (walshButterflies 0 f).1 s=f s := rfl
