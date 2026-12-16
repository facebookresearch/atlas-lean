/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GPYSieveWeights

/-!
# Tests for the Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights

The twin-prime set $\{0, 2\}$ is admissible, since it misses the residue class of $1$ modulo every
prime, so the hypotheses of `gpySieveWeights` hold together. For it, with $R = 2$ and $\ell = 0$:
$\lambda_0 = 0$, $\lambda_1 = (\log 2)^2 / 2 \ne 0$, $\lambda_3 = 0$ because $3 > R$, and every
weight $w_n$ is nonnegative.
-/

@[expose] public noncomputable section

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.GPYSieveWeights

/-- The twin-prime set `{0, 2}` misses the residue class of `1` modulo every prime. -/
theorem isAdmissibleFinset_zero_two : IsAdmissibleFinset ({0, 2} : Finset ℤ) := by
  intro p hp
  have := Fact.mk hp
  refine ⟨1, fun h hh => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl
  · simp
  · intro h2
    have h1 : (1 : ZMod p) + 1 = 1 := by exact_mod_cast h2
    simp at h1

-- The weights of `{0, 2}` with `R = 2` and `ℓ = 0`.
private def twinWeights :=
  gpySieveWeights {0, 2} 2 rfl isAdmissibleFinset_zero_two le_rfl 2 le_rfl 0

example : twinWeights.1.1 0 = 0 := twinWeights.2.1

example : twinWeights.1.1 1 = Real.log 2 ^ 2 / 2 := by
  rw [twinWeights.2.2.1 1 one_pos]
  norm_num
  ring

example : twinWeights.1.1 1 ≠ 0 := by
  rw [twinWeights.2.2.1 1 one_pos]
  norm_num

example : twinWeights.1.1 3 = 0 := by
  rw [twinWeights.2.2.1 3 (by norm_num)]
  norm_num

example (n : ℤ) : 0 ≤ twinWeights.1.2.2 n := by
  rw [twinWeights.2.2.2.2 n]
  exact sq_nonneg _

end MathlibExtTest.NumberTheory.GPYSieveWeights
