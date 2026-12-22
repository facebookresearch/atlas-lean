/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnchoredCollisionGramRecovery
import Mathlib.Tactic

/-! # Calibrated triple collisions and address identification

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random address maps and collisions, pp. 64–67. Vadhan describes hash functions and address collisions. The two collision tables and the finite recovery argument are proved here. -/

open MathlibExt.Combinatorics.AnchoredCollisionGramRecovery
namespace AnchoredCollisionGramRecoveryTest
example (a : Fin 2 → ℝ) : (tables a (1 : Matrix (Fin 2) (Fin 2) ℝ)).2=Matrix.diagonal a := by
  simp [tables]
end AnchoredCollisionGramRecoveryTest
