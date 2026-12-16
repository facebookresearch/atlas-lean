/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.DistinctRootAnnihilator

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Eigenspace.DistinctRootAnnihilator

-- Recover the product of the two shifted powers, allowing any two distinct complex eigenvalues.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V)
    (a b : ℂ) (hab : a ≠ b) (he : ∀ z, T.HasEigenvalue z ↔ z = a ∨ z = b) :
    (T - a • 1) ^ (finrank ℂ V - 1) * (T - b • 1) ^ (finrank ℂ V - 1) = 0 := by
  classical
  have hr : T.charpoly.roots.toFinset = {a, b} := by
    ext z
    simp only [Multiset.mem_toFinset, mem_roots T.charpoly_monic.ne_zero,
      ← T.hasEigenvalue_iff_isRoot_charpoly, he, Finset.mem_insert, Finset.mem_singleton]
  have h := T.aeval_pow_prod_distinct_roots_eq_zero (IsAlgClosed.splits _)
  rw [hr, Finset.prod_pair hab, Finset.card_pair hab, mul_pow,
    show finrank ℂ V + 1 - 2 = finrank ℂ V - 1 by omega] at h
  simpa only [map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using h

-- With as many distinct eigenvalues as dimensions, one copy of each factor already suffices.
example {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (hs : T.charpoly.Splits)
    (hsimple : T.charpoly.roots.toFinset.card = finrank K V) :
    aeval T (∏ a ∈ T.charpoly.roots.toFinset, (X - C a)) = 0 := by
  simpa only [hsimple, Nat.add_sub_cancel_left, pow_one] using
    T.aeval_pow_prod_distinct_roots_eq_zero hs

end MathlibExtTest.LinearAlgebra.Eigenspace.DistinctRootAnnihilator
