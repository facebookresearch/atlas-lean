/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Identities

open Real ArithmeticFunction

-- The constant in the asymptotic is independent of the integer cutoff.
example : ∃ C : ℝ, ∀ N : ℕ, 1600 ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, |(moebius n : ℝ)| / n) - (6 / π ^ 2 * Real.log N + C)| ≤
      6.09 / √N := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.ElMarraki.squarefree_strong_logarithmic_mean
  exact ⟨C, fun N hN => by simpa using hC N (by exact_mod_cast hN)⟩

#print axioms MetaMathlibExt.ElMarraki.squarefree_strong_logarithmic_mean
