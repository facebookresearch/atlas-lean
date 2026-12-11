/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algorithms.AssignmentDualGap
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace AssignmentDual

/-- The row potential induced by integer object prices, defined by
`rowPotential c p i = min_k (c i k + p k)`.
The person index witnesses that the set of objects is nonempty. -/
def rowPotential {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun k ↦ c i k + p k

/-- **Epsilon-complementary slackness for the square assignment problem.** For integer costs
`c` and integer object prices `p`, specify the predicate on permutations `σ` and real tolerances
`ε` that holds exactly when `ε ≥ 0` and every assigned adjusted cost is at most the induced
row potential plus `ε`. Here `rowPotential c p i = min_k (c i k + p k)`; the corresponding
column potential in the dual certificate is `fun j ↦ -(p j : ℝ)`.
No positivity assumption on `n` is needed: a row index witnesses nonemptiness for its minimum.

Sources: D. P. Bertsekas, *Network Optimization: Continuous and Discrete Models*,
Athena Scientific, 1998; D. P. Bertsekas, *The Auction Algorithm: A Distributed Relaxation
Method for the Assignment Problem*, Annals of Operations Research 14, 1988. -/
def_wanted epsilonComplementarySlackness {n : ℕ}
    (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) :
    { P : Equiv.Perm (Fin n) → ℝ → Prop //
      ∀ (σ : Equiv.Perm (Fin n)) (ε : ℝ),
        P σ ε ↔ 0 ≤ ε ∧ ∀ i,
          ((c i (σ i) + p (σ i) : ℤ) : ℝ) ≤ (rowPotential c p i : ℝ) + ε }

end AssignmentDual
