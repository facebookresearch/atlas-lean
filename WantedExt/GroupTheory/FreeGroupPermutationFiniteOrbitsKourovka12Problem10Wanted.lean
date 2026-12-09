/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Free groups of permutations with finitely many orbits (Kourovka Notebook Problem 12.10)

Kourovka Notebook, Archive of Solved Problems, Problem 12.10 (P. Neumann; A. M. W. Glass): can the
free group on two generators be embedded in `Sym(ℕ)` so that the image of every non-identity element
has only a finite number of orbits?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10`, along with its other
import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10
