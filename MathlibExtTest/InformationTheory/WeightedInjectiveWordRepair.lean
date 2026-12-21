/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WeightedInjectiveWordRepair
import Mathlib.Tactic

/-! # Minimum-price repairs to injective words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, words and Hamming substitutions, pp. 132–134. Vadhan models finite words and coordinate substitutions. The injective-output requirement and minimum-price representative criterion are proved here. -/

open MathlibExt.InformationTheory.WeightedInjectiveWordRepair
namespace WeightedInjectiveWordRepairTest
-- Two copies of false cannot both be kept by a bijection on Bool.
example : saved (fun _ : Bool ↦ false) id (fun i ↦ if i then 3 else 5)=5 := by decide
end WeightedInjectiveWordRepairTest
