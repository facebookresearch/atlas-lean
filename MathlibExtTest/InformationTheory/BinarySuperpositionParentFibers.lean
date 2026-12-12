/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinarySuperpositionParentFibers
import Mathlib.Tactic

/-! # Fibers of binary two-parent addition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.3, pp. 132–133; §5.5, Problem 5.4, pp. 160–161. Vadhan defines codewords and describes linear codes. The coordinate-sum observation and identifiability criterion are proved here. -/

open MathlibExt.InformationTheory.BinarySuperpositionParentFibers
namespace BinarySuperpositionParentFibersTest
-- Two disjoint singleton parents give the same report as empty and their union.
example : report ({false} : Finset Bool) {true}=report ∅ {false,true} := by decide +kernel
end BinarySuperpositionParentFibersTest
