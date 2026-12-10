/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lacunary sequences whose reciprocal sums contain an interval of rationals (Erdős Problem 355)

Erdős Problem 355: is there a lacunary sequence `A ⊆ ℕ` (`a_{n+1} / a_n ≥ λ > 1`) such that the sums
`∑_{a ∈ A'} 1/a` over finite `A' ⊆ A` contain all rationals in some open interval?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355`, along with its other
imports.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.LacunaryReciprocalSumsRationalsErdosProblem355
