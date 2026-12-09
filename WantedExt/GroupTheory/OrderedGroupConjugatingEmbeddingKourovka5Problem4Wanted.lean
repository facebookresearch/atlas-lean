/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Conjugating positive elements in extensions of ordered groups (Kourovka Notebook Problem 5.4)

Kourovka Notebook, Archive of Solved Problems, Problem 5.4 (V. V. Bludov): let g and h be positive
elements of a linearly ordered group G; can one always embed G in a linearly ordered group in such a
way that g and h are conjugate?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import MathlibExt.GroupTheory.OrderedGroupThreeClassesEmbeddingKourovka11Problem68

@[expose] public section

namespace MathlibExt.GroupTheory.OrderedGroupConjugatingEmbeddingKourovka5Problem4Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.4 (V. V.
Bludov). UnsolvedMath record UM-00700288 (`KOU-5.4`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A linearly ordered group is a group with a total order invariant under left and right multiplication
(`LinearOrder`, `MulLeftMono`, `MulRightMono`); an embedding is an injective homomorphism preserving
the order, here a strictly monotone homomorphism.
-/



end MathlibExt.GroupTheory.OrderedGroupConjugatingEmbeddingKourovka5Problem4Wanted
