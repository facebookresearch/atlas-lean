/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedBankMergeOptima
import Mathlib.Tactic

/-! # Simultaneous optima when merging two bucket banks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static hash storage, pp. 66–67. Vadhan studies hashing collisions for distinct keys. The collision part is the rearrangement inequality and its equality case; the peak-load comparison is derived here. -/

open MathlibExt.Combinatorics.PairedBankMergeOptima
namespace PairedBankMergeOptimaTest
-- Pairing (1,4) with (5,2) creates 13 cross-bank pairs, whereas reversing the
-- second bank first creates 22 and puts the two heaviest buckets together.
private def a (i : Fin 2) := if i=0 then 1 else 4
private def b (i : Fin 2) := if i=0 then 5 else 2
example : added a b (Equiv.refl _)=13 ∧ added a b (Equiv.swap 0 1)=22 := by decide +kernel
end PairedBankMergeOptimaTest
