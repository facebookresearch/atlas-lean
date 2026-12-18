/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace WantedExt.GroupTheory.CyclicPrimePowNotSemidirectWanted

/-- **Cyclic groups of order $p^n$ with $n \ge 2$ are not semidirect products of proper
subgroups.** Let $p$ be a prime, $n \ge 2$, and $G$ a finite cyclic group of order $p^n$.
Then there are no subgroups $H \ne G$ and $K \ne G$ of $G$ with $H$ normal in $G$,
$HK = G$ and $H \cap K = \{1\}$.

Sources: K. Conrad, _Semidirect products_, §11, opening paragraph and Example 11.1, p. 23;
Theorem 4.1, p. 7. J. S. Milne, _Group Theory_, v4.01, Definition 3.8, (15), p. 46, and
Summary 3.20(a), p. 50; Example 6.30(b) and proof, p. 98; Example 3.9(d), p. 47,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted cyclic_prime_pow_not_semidirect
    (G : Type*) [Group G] [Finite G] [IsCyclic G]
    (p n : ℕ) (hp : Nat.Prime p) (hn : 2 ≤ n) (hcard : Nat.card G = p ^ n) :
    ¬ ∃ (H K : Subgroup G), H ≠ ⊤ ∧ K ≠ ⊤ ∧ H.Normal ∧ H ⊔ K = ⊤ ∧ H ⊓ K = ⊥

end WantedExt.GroupTheory.CyclicPrimePowNotSemidirectWanted
