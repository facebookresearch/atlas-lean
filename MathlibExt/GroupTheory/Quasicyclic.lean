/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index

/-!
# Quasicyclic groups

`IsQuasicyclic` describes the infinite abelian groups all of whose proper subgroups are finite.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ChernikovSubgroupLatticeDimensionKourovka11Problem116Wanted

/-- **Quasicyclic group.** A group $Q$ is quasicyclic if it is abelian and infinite and every
proper subgroup of $Q$ is finite.

These are exactly the Prüfer groups $C_{p^\infty}$ for primes $p$. -/
def IsQuasicyclic (Q : Type*) [Group Q] : Prop :=
  (∀ a b : Q, a * b = b * a) ∧ Infinite Q ∧ ∀ K : Subgroup Q, K ≠ ⊤ → (K : Set Q).Finite

end MathlibExt.GroupTheory.ChernikovSubgroupLatticeDimensionKourovka11Problem116Wanted
