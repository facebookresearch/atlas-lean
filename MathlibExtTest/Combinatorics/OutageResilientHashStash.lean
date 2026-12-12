/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OutageResilientHashStash
import Mathlib.Tactic

/-! # Flexible hash placement after slot outages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hash tables, pp. 66–67. Vadhan considers injective placement in a hash table. The multiple-choice, shared-stash model with adversarial failed slots is analyzed here. -/

open MathlibExt.Combinatorics.OutageResilientHashStash
namespace OutageResilientHashStashTest
-- With no ordinary slots a single overflow position serves one key.
example : places (fun _ : Unit ↦ (∅ : Finset Bool)) ∅ 1 :=
  ⟨fun _ ↦ Sum.inr 0,Function.injective_of_subsingleton _,by simp⟩
end OutageResilientHashStashTest
