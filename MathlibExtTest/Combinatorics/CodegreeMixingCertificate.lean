/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CodegreeMixingCertificate
import Mathlib.Tactic

/-! # Ordered walks, simple cycles, and equality in the mixing certificate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Lemma 4.15 pp. 89–90, gives expander mixing. These
examples check the separate codegree certificate, including unequal side sizes. -/

open Finset Matrix MathlibExt.Combinatorics.CodegreeMixing

private def complete (_ : Fin 2) : Finset (Fin 3) := univ
private def matching (i : Bool) : Finset Bool := {i}

example : walks complete = 36 ∧ cycles complete = 3 := by decide +kernel
example : walks matching = 2 ∧ cycles matching = 0 := by decide +kernel

example : walks complete = 4 * cycles complete + 18 + 6 := by
  simpa using correction complete (d := 3) (e := 2) (by decide +kernel) (by decide +kernel)

-- For the diagonal matching, the edge fraction between equal singletons is 1/2, not 1/4.
-- Its normalized trace excess is 1, so the certified upper bound of 1/4 is attained.
example : let a : ℝ := 1 / 2
    |a - a * a| = √(√((walks matching : ℝ) - 1)) * √(a * (1 - a)) * √(a * (1 - a)) := by
  have h : walks matching = 2 := by decide +kernel
  norm_num [h, Real.sqrt_mul, Real.sqrt_div]

example (x : Bool → ℝ) (hx : ∑ i, x i = 0) :
    let a : Matrix Bool Bool ℝ := fun i j ↦ if j ∈ (matching i) then 1 else 0
    (x ᵥ* a) ⬝ᵥ (x ᵥ* a) = x ⬝ᵥ x := by
  simpa using constant_codegrees matching (d := 1) (l := 0) (by decide +kernel)
    (by decide +kernel) x hx
