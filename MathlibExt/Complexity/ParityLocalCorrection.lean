/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Local correction of parity.** Suppose a sign-valued oracle on the Boolean cube disagrees
with a parity on at most an $\varepsilon$ fraction of inputs. For each fixed input $x$, query the
oracle at a uniform point $y$ and at its translate $yx$, and multiply the answers. The probability
of returning the wrong parity at $x$ is at most $2\varepsilon$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §1.6, Proposition 1.31, p. 33. -/
theorem localCorrection_error_le {n : ℕ} (f : BoolCube n → Bool) (S : Finset (Fin n)) {ε : ℝ}
    (h : boolDist (fun y => cubeVal (f y)) (cubeChi n S) ≤ ε) (x : BoolCube n) :
    (𝔼 y, if cubeVal (f y) * cubeVal (f (cubeMul y x)) ≠ cubeChi n S x then (1 : ℝ) else 0) ≤
      2 * ε := by
  let bad (y : BoolCube n) : ℝ := if cubeVal (f y) ≠ cubeChi n S y then 1 else 0
  have pt (y) : (if cubeVal (f y) * cubeVal (f (cubeMul y x)) ≠ cubeChi n S x then (1 : ℝ)
      else 0) ≤ bad y + bad (cubeMul y x) := by
    by_cases e : cubeVal (f y) = cubeChi n S y <;>
      by_cases e' : cubeVal (f (cubeMul y x)) = cubeChi n S (cubeMul y x)
    · rw [e, e', cubeChi_cubeMul, ← mul_assoc, cubeChi_mul_self, one_mul]
      simp [bad, e, e']
    all_goals simp only [bad]; split_ifs <;> norm_num at *
  have le := expect_le_expect (s := univ) (fun y _ => pt y)
  rw [expect_add_distrib, expect_comp_cubeMul] at le
  change (𝔼 y, bad y) ≤ ε at h
  linarith

end BooleanCube
