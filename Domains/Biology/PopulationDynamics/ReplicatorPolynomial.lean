/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The two-strategy replicator polynomial

The declaration retains its original qualified name so the persistence article and its clients
continue to refer to the very same polynomial. `EvolutionaryGame` exports a shorter spelling.
-/

@[expose] public section

namespace WantedExt.Biology.ReplicatorPolynomialPersistenceWanted

/-- The replicator polynomial `fₙ(y) = ∑_{i=0}^n (n choose i) aᵢ yⁱ` for a
coefficient vector `a : Fin (n + 1) → ℝ`, where `aᵢ` is the payoff difference
between the two strategies when `i` of the `n` co-players use the first one.

Sources:
M. H. Duong, H. M. Tran and T. A. Han, arXiv:1708.01672v3, §2, (5);
V. H. Can, M. H. Duong and V. H. Pham, arXiv:1804.05908, §1. -/
noncomputable def replicatorPoly (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) * a i * y ^ (i : ℕ)

end WantedExt.Biology.ReplicatorPolynomialPersistenceWanted

namespace EvolutionaryGame

export WantedExt.Biology.ReplicatorPolynomialPersistenceWanted (replicatorPoly)

end EvolutionaryGame
