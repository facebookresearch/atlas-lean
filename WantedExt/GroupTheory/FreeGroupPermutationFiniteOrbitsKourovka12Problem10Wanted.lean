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

This module re-exports the proved statement from
`MathlibExt.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10`, along with its other
import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.10 (A. M. W.
Glass). UnsolvedMath record UM-00700830 (`KOU-12.10`), dataset ulamai/UnsolvedMath v1.8.0.

An embedding is an injective homomorphism `F₂ → Equiv.Perm ℕ`. The orbits of a permutation are the
orbits of the cyclic subgroup it generates.
-/
