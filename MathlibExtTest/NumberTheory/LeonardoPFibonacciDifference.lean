/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply

open MathlibExt.NumberTheory.LeonardoPWanted MetaMathlibExt

-- The initial window gives `F₂(1) = 1` and `A₂(1) - A₂(-1) = 1`.
example : (fibonacciP 2 1 : ℤ) = seqAZ 2 1 - seqAZ 2 (1 - 2) := by
  have ha : seqAZ 2 (-1) = 0 := seqAZ_of_mem_zero 2 (-1) (by decide) (by decide)
  norm_num [fibonacciP_eq_one 2 1 (by decide) (by decide),
    seqAZ_of_mem_one 2 1 (by decide) (by decide), ha]

-- The two recurrences give `F₂(5) = 3` and `A₂(5) - A₂(3) = 5 - 2`.
example : (fibonacciP 2 5 : ℤ) = seqAZ 2 5 - seqAZ 2 (5 - 2) := by
  have hf₁ := fibonacciP_eq_one 2 1 (by decide) (by decide)
  have hf₂ := fibonacciP_eq_one 2 2 (by decide) (by decide)
  have hf₃ := fibonacciP_rec 2 3 (by decide)
  norm_num [hf₂] at hf₃
  have hf₄ := fibonacciP_rec 2 4 (by decide)
  norm_num [hf₁, hf₃] at hf₄
  have hf₅ := fibonacciP_rec 2 5 (by decide)
  norm_num [hf₂, hf₄] at hf₅
  have ha₀ := seqAZ_of_mem_zero 2 0 (by decide) (by decide)
  have ha₁ := seqAZ_of_mem_one 2 1 (by decide) (by decide)
  have ha₂ := seqAZ_of_mem_one 2 2 (by decide) (by decide)
  have haNeg₁ := seqAZ_of_mem_zero 2 (-1) (by decide) (by decide)
  have haNeg₂ := seqAZ_of_mem_zero 2 (-2) (by decide) (by decide)
  have ha₃ := seqAZ_rec 2 (by decide) 3
  norm_num [ha₁, ha₂, haNeg₂] at ha₃
  have ha₄ := seqAZ_rec 2 (by decide) 4
  norm_num [ha₂, ha₃, haNeg₁] at ha₄
  have ha₅ := seqAZ_rec 2 (by decide) 5
  norm_num [ha₀, ha₃, ha₄] at ha₅
  have hF : fibonacciP 2 5 = 3 := hf₅
  have hA : seqAZ 2 5 - seqAZ 2 (5 - 2) = 3 := by norm_num [ha₃, ha₅]
  rw [hF, hA]
  norm_num

example : (fibonacciP 2 5 : ℤ) = seqAZ 2 5 - seqAZ 2 (5 - 2) :=
  fibonacciP_eq_seqAZ_sub 2 5 (by decide) (by decide)

private def seqAZRhs (n : ℕ) : ℤ :=
  seqAZ 3 ((n : ℤ) - 1) + seqAZ 3 ((n : ℤ) - 3 - 1) +
    (if n % 3 = 1 % 3 then 1 else 0)

-- The original recurrence computes A₃(4) = 2 and A₃(5) = 3. The correction is 1 at
-- n = 4 and 0 at n = 5; evaluate the two proposed right-hand sides independently.
example : (seqAZ 3 4 = 2 ∧ seqAZRhs 4 = 2) ∧ (seqAZ 3 5 = 3 ∧ seqAZRhs 5 = 3) := by
  have h0 := seqAZ_of_mem_zero 3 0 (by decide) (by decide)
  have h1 := seqAZ_of_mem_one 3 1 (by decide) (by decide)
  have h2 := seqAZ_of_mem_one 3 2 (by decide) (by decide)
  have h3 := seqAZ_of_mem_one 3 3 (by decide) (by decide)
  have hneg3 := seqAZ_of_mem_zero 3 (-3) (by decide) (by decide)
  have hneg2 := seqAZ_of_mem_zero 3 (-2) (by decide) (by decide)
  have h4 := seqAZ_rec 3 (by decide) 4
  norm_num [h1, h3, hneg3] at h4
  have h5 := seqAZ_rec 3 (by decide) 5
  norm_num [h2, h4, hneg2] at h5
  norm_num [seqAZRhs, h0, h1, h3, h4, h5]

example : seqAZ 3 4 = seqAZRhs 4 :=
  seqAZ_recurrence 3 4 (by decide) (by decide)
