/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Decidability of being a derived subgroup (Kourovka Notebook Problem 21.32)

Kourovka Notebook, Problem 21.32 (P. J. Cameron), marked solved in the 21st issue: is the following
problem decidable, and if so, what is its complexity? Given a finite group `G`, is there a finite
group `H` such that the derived subgroup of `H` is isomorphic to `G`?

This module re-exports the proved statement from
`MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32`, along with its other
import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 21.32 (P. J. Cameron). UnsolvedMath record
UM-00002541 (`KOU-21.32`), dataset ulamai/UnsolvedMath v1.8.0.

A finite group is given by its multiplication table on `Fin n`, coded as a list of `n` rows of
natural numbers (a `Primcodable` type); a code satisfies the predicate when it is the table of a
group structure on `Fin n` whose group is the derived subgroup of some finite group. Decidability is
`ComputablePred`. The complexity question is not formalized.
-/
