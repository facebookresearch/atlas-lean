/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Schnirelmann density of sums with an exact basis (exact-basis variant of Erdős Problem 35)

Erdős Problem 35: let `B ⊆ ℕ` be an additive basis of order `k` with `0 ∈ B`. Is it true that for
every `A ⊆ ℕ`, `d_s(A + B) ≥ α + α (1 - α) / k`, where `α = d_s(A)` is the Schnirelmann density?
This module records Plünnecke's exact-basis variant, in which every `n ∈ ℕ` is a sum of exactly `k`
elements of `B`; with erdosproblems.com's asymptotic notion of basis the claim is false.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Schnirelmann
public import MathlibExt.NumberTheory.SchnirelmannExactBasisSumBound

/-!
The proposition and proof for the exact-basis variant of Erdős Problem 35 are defined in the
publicly imported `MathlibExt.NumberTheory.SchnirelmannExactBasisSumBound` module under their
original names.
-/
