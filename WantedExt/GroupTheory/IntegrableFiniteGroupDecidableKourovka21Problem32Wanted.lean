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

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32`, along with its other
imports.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32
