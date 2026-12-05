/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Beck--Fiala discrepancy conjecture
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.BeckFialaDiscrepancyWanted

/-!
The Beck--Fiala conjecture concerns finite set systems of bounded degree. If
each ground element belongs to at most `t` sets, it predicts signs on the
ground elements for which the signed sum on every set is bounded by one
universal constant times `sqrt t`.

The cardinality in the hypothesis is the degree of a ground element, and the
final absolute-value inequalities express the discrepancy of every set.

Source: J. Beck and T. Fiala, *"Integer-making" theorems*, Discrete Applied
Mathematics 3 (1981), 1--8.
-/

/-- A universal constant times the square root of the maximum element degree
bounds the discrepancy of every finite set system. -/
def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n m t : ℕ) (S : Fin m → Finset (Fin n)),
      (∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) →
        ∃ chi : Fin n → ℝ,
          (∀ j, chi j = 1 ∨ chi j = -1) ∧
          ∀ i, |∑ j ∈ S i, chi j| ≤ C * Real.sqrt t

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Exact implication: apply Komlos to
the incidence columns v_j/sqrt(t) (element j lies in <= t sets, so ||v_j||_2 <= sqrt t); signs
give every set sum |sum_{j in S_i} chi_j| <= K sqrt t. Repo target (exists C>0, all set systems
S : Fin m -> Finset (Fin n) of max element degree t, +-1 colouring with all set discrepancies <=
C sqrt t) follows with C = K; t=0 is trivial. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Guo, Fang and Lu, Vector
balancing via directional total variation, arXiv:2609.11189 (Komlos constant 3 sqrt(2 pi)),
https://arxiv.org/abs/2609.11189; Karingula and Lovett, An elementary proof of the Komlos
conjecture, arXiv:2609.20979 (Komlos constant 36), https://arxiv.org/abs/2609.20979. Moved from
`OpenConjectures/Combinatorics/BeckFialaDiscrepancy`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.BeckFialaDiscrepancyWanted
