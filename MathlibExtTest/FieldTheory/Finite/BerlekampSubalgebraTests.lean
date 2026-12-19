/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.BerlekampSubalgebra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the Berlekamp subalgebra

* Scalars lie in the Berlekamp subalgebra of every quotient.
* Over `𝔽₂`, the class of `X` lies in the Berlekamp subalgebra of `𝔽₂[X]/(X² + X)`, where
  `X² + X = X (X + 1)` has two irreducible factors.
* Over `𝔽₂`, the class of `X` does not lie in the Berlekamp subalgebra of `𝔽₂[X]/(X² + X + 1)`,
  where `X² + X + 1` is irreducible: there `X² = X + 1`.
-/

open Polynomial

namespace FiniteField.BerlekampSubalgebraTests

-- Scalars are fixed by the `q`-power map.
example {K : Type*} [Field K] [Fintype K] (f : K[X]) (c : K) :
    algebraMap K (AdjoinRoot f) c ∈ berlekampSubalgebra f :=
  Subalgebra.algebraMap_mem _ c

-- Over `𝔽₂`, `X² = -X = X` in `𝔽₂[X]/(X² + X)`, so the class of `X` is fixed.
example : AdjoinRoot.root (X ^ 2 + X : (ZMod 2)[X]) ∈ berlekampSubalgebra (X ^ 2 + X) := by
  rw [mem_berlekampSubalgebra_iff, ZMod.card]
  have h : (AdjoinRoot.root (X ^ 2 + X : (ZMod 2)[X])) ^ 2 +
      AdjoinRoot.root (X ^ 2 + X : (ZMod 2)[X]) = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_add, AdjoinRoot.mk_self]
  have two : (2 : AdjoinRoot (X ^ 2 + X : (ZMod 2)[X])) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot (X ^ 2 + X : (ZMod 2)[X]))) 2,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination h - AdjoinRoot.root (X ^ 2 + X : (ZMod 2)[X]) * two

-- Over `𝔽₂`, `X² = X + 1 ≠ X` in `𝔽₂[X]/(X² + X + 1)`, so the class of `X` is not fixed.
example :
    AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X]) ∉ berlekampSubalgebra (X ^ 2 + X + 1) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).degree ≠ 0 := by
    rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]).degree = 2 by compute_degree!]
    decide
  have := AdjoinRoot.nontrivial (X ^ 2 + X + 1 : (ZMod 2)[X]) hdeg
  rw [mem_berlekampSubalgebra_iff, ZMod.card]
  have h : (AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])) ^ 2 +
      AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X]) + 1 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_add, ← map_one (AdjoinRoot.mk _), ← map_add,
      AdjoinRoot.mk_self]
  have two : (2 : AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X]))) 2,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  intro hfix
  have h1 : (1 : AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])) = 0 := by
    linear_combination h - hfix - AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X]) * two
  exact one_ne_zero h1

end FiniteField.BerlekampSubalgebraTests
