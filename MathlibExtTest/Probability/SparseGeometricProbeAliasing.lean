/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SparseGeometricProbeAliasing
import Mathlib.Tactic

/-! # Aliasing in deterministic geometric identity probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4 and the univariate identity test, p. 14. Vadhan bounds error of random evaluations. This deterministic sparse probe criterion instead uses the Vandermonde identity on the distinct base powers. -/

open MathlibExt.Probability.SparseGeometricProbeAliasing
namespace SparseGeometricProbeAliasingTest
-- With base -1, exponents zero and two have identical base powers. The nonzero
-- polynomial 1-X² is invisible at every scheduled probe, although its constant term is one.
private def e : Bool → ℕ := fun b ↦ if b then 2 else 0
private def c : Bool → ℚ := fun b ↦ if b then -1 else 1
example (k : ℕ) : probe (-1) e c k = 0 := by
  have eq : (((-1:ℚ)^k)^2)=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp [probe,e,c,eq]
end SparseGeometricProbeAliasingTest
