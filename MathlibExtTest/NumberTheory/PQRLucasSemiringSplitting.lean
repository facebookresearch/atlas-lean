/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PQRLucasSemiringSplitting
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The minimum permitted index works even when both deformation parameters are zero.
example : pqRLucas 2 4 (3 : ℕ) 5 0 0 1 2 = 0 := by
  rw [pqRLucas_eq_mul_add (by decide) (by decide)]
  norm_num [pqRFibonacci, pqBinomial]

-- The first nonzero companion contribution survives the same zero-parameter specialization.
example : pqRLucas 2 4 (3 : ℕ) 5 0 0 1 3 = 25 := by
  rw [pqRLucas_eq_mul_add (by decide) (by decide)]
  norm_num [pqRFibonacci, pqBinomial, Finset.sum_range_succ, Nat.choose]

-- The parameters here are nonzero zero divisors and their product is zero.
example : pqRLucas 1 2 (1 : ZMod 6) 1 2 3 1 4 = 1 := by
  rw [pqRLucas_eq_mul_add (by decide) (by decide)]
  norm_num [pqRFibonacci, pqBinomial, Finset.sum_range_succ, Nat.choose]
  decide +kernel

#print axioms pqRLucas_eq_mul_add
