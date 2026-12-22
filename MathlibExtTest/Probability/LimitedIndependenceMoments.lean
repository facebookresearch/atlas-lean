/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LimitedIndependenceMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# The fourth moment can distinguish a parity constraint from independent bits

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.8, p. 77, asks for the $k$-wise upper bound. This
calculation tests why mere pairwise independence does not justify fourth-moment factorization.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace LimitedIndependenceMomentsTest

open Finset MathlibExt.Probability.LimitedIndependenceMoments

/-- **Pairwise fair bits with a different fourth moment.** Sample three fair bits and append
their parity. On all eight equiprobable outcomes every assignment to two distinct coordinates
occurs twice; hence each bit has mean one half and the sum has mean two. Its centered fourth
moment is four. For the uniform four-bit word the analogous moment is only $5/2$. This does
not say that the numerical tail bound is violated at this small sample size.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 3.8, p. 77, uses independence through order four at $k=4$.
The parity example, uniformity checks and exact moment comparison are computed here. -/
theorem parity_four :
    let bit := fun (s : ℕ) (i : Fin 4) ↦ s.testBit i.val
    let X := fun (s : Fin 8) (i : Fin 4) ↦ if i = 3 then
      (bit s 0 ^^ bit s 1 ^^ bit s 2) else bit s i
    let Y := fun (s : Fin 16) (i : Fin 4) ↦ bit s i
    let weight := fun (x : Fin 4 → Bool) ↦ #{i | x i = true}
    (∀ (i j : Fin 4), i ≠ j → ∀ a b : Bool, #{s : Fin 8 | X s i = a ∧ X s j = b} = 2) ∧
      (∀ x : Fin 4 → Bool, #{s : Fin 16 | ∀ i, Y s i = x i} = 1) ∧
      avg (fun _ : Fin 8 ↦ (1/8 : ℝ)) (fun s ↦ ((weight (X s) : ℝ) - 2)^4) = 4 ∧
      avg (fun _ : Fin 16 ↦ (1/16 : ℝ)) (fun s ↦ ((weight (Y s) : ℝ) - 2)^4) = 5/2 := by
  intro bit X Y weight
  have hx : (∑ s : Fin 8, ((weight (X s) : ℤ) - 2)^4) = 32 := by
    dsimp only [weight, X, bit]; decide +kernel
  have hy : (∑ s : Fin 16, ((weight (Y s) : ℤ) - 2)^4) = 40 := by
    dsimp only [weight, Y, bit]; decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [X, bit]; decide +kernel
  · dsimp only [Y, bit]; decide +kernel
  · have h : (∑ s : Fin 8, ((weight (X s) : ℝ) - 2)^4) = 32 := by exact_mod_cast hx
    norm_num [avg, ← mul_sum, h]
  · have h : (∑ s : Fin 16, ((weight (Y s) : ℝ) - 2)^4) = 40 := by exact_mod_cast hy
    norm_num [avg, ← mul_sum, h]

end LimitedIndependenceMomentsTest
