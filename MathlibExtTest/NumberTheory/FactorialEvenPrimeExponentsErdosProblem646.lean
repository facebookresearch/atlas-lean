/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646
import Mathlib.Data.Set.Finite.Basic

/-!
# Tests for even prime exponents in factorials

The infinitude theorem gives simultaneous even exact valuations at the distinct primes `2` and `3`,
and consequently qualifying factorial indices above every natural-number bound.
-/

namespace MathlibExtTest.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646

open MathlibExt.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646Wanted

private theorem two_three_infinite :
    {n : ℕ | Even (padicValNat 2 n.factorial) ∧ Even (padicValNat 3 n.factorial)}.Infinite := by
  have h := factorialEvenExponentsInfinite_holds {2, 3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide)
  simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] using h

example (N : ℕ) :
    ∃ n > N, Even (padicValNat 2 n.factorial) ∧ Even (padicValNat 3 n.factorial) := by
  obtain ⟨n, hn, hN⟩ := two_three_infinite.exists_notMem_finset (Finset.range (N + 1))
  exact ⟨n, by simpa using hN, hn⟩

end MathlibExtTest.NumberTheory.FactorialEvenPrimeExponentsErdosProblem646
