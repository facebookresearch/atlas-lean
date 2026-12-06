/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedy
public import Mathlib.Order.Minimal
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# p-systems
-/

namespace Cslib.Algorithms.Lean.TimeM

/-- **Definition of a p-system.** A family of independent subsets of a finite ground set `E`
contains the empty set and is closed under taking subsets. It is a p-system precisely when,
for every `Y ⊆ E`, any two inclusion-maximal independent subsets `A` and `B` of `Y` satisfy
`|A| ≤ p * |B|`.

The wanted data is a predicate together with this specification. The numeric type is an
ordered semiring, so the parameter may be natural, rational or real; no lower bound on `p`
is imposed.

Sources: T. A. Jenkyns, *The Efficacy of the Greedy Algorithm*, Proceedings of the 7th
Southeastern Conference on Combinatorics, Graph Theory and Computing (1976);
G. Călinescu, C. Chekuri, M. Pál and J. Vondrák, *Maximizing a Monotone Submodular Function
Subject to a Matroid Constraint*, SIAM Journal on Computing 40(6) (2011). -/
public def_wanted pSystemDefinition {α R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] :
    { IsPSystem : Finset α → (Finset α → Bool) → R → Prop //
      ∀ (E : Finset α) (indep : Finset α → Bool) (p : R),
        IsPSystem E indep p ↔
          (∀ A : Finset α, indep A = true → A ⊆ E) ∧
          indep ∅ = true ∧
          (∀ A B : Finset α, A ⊆ B → indep B = true → indep A = true) ∧
          ∀ Y : Finset α, Y ⊆ E → ∀ A B : Finset α,
            Maximal (fun S : Finset α => S ⊆ Y ∧ indep S = true) A →
            Maximal (fun S : Finset α => S ⊆ Y ∧ indep S = true) B →
            (A.card : R) ≤ p * (B.card : R) }

end Cslib.Algorithms.Lean.TimeM
