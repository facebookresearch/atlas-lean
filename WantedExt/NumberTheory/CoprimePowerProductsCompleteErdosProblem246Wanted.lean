/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Completeness of `{a^k b^l}` (Erdős Problem 246)

Erdős Problem 246: let `a, b ≥ 2` and `(a, b) = 1`. The set `{a^k b^l : k, l ≥ 0}` is complete:
every sufficiently large integer is a sum of distinct integers of this form.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.NumberTheory.CoprimePowerProductsComplete
