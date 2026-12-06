/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs
public import MathlibExt.Combinatorics.Optimization.GoemansWilliamsonConstant
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation

open scoped BigOperators NNReal

/-- Variables use `some`; `none` is the reference. Out-of-range indices use the reference. -/
def literalIndex (n x : ℕ) : Option (Fin n) :=
  if h : x < n then some ⟨x, h⟩ else none

/-- Positive literals have sign `1`, and negative literals have sign `-1`. -/
def polarity (b : Bool) : ℝ := if b then 1 else -1

/-- The signed-pair clause score, with the reference indexed by `none`. -/
noncomputable def clauseScore (n : ℕ)
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (C : Cslib.Logic.LegacyPL.CNFClause) : ℝ :=
  match C with
  | [] => 0
  | [(x, b)] => (1 + polarity b * Y none (literalIndex n x)) / 2
  | [(x, b), (z, c)] =>
      (1 + polarity b * Y none (literalIndex n x)) / 4 +
      (1 + polarity c * Y none (literalIndex n z)) / 4 +
      (1 - polarity b * polarity c * Y (literalIndex n x) (literalIndex n z)) / 4
  | _ => 0

open Classical in
/-- The satisfied weight, assigning `false` outside the instance's finite variable set. -/
noncomputable def satisfiedWeight (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) (a : Fin F.1 → Bool) : ℝ :=
  ∑ k : Fin F.2.1.length,
    if Cslib.Logic.LegacyPL.CNFClause.Satisfies
        (fun x => if h : x < F.1 then a ⟨x, h⟩ else false) (F.2.1.get k)
    then (w k : ℝ) else 0

/-- The maximum satisfied weight over the finite, nonempty set of Boolean assignments. -/
noncomputable def maximumSatisfiedWeight (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : ℝ :=
  sSup (Set.range (satisfiedWeight F w))

open Classical in
/-- A variable is true precisely when its sign agrees with the reference sign. -/
noncomputable def signAssignment (F : MaxTwoSatInstance)
    (y : Option (Fin F.1) → ℝ) : Fin F.1 → Bool :=
  fun x => decide (y (some x) = y none)

/-- The weighted signed-pair objective, counting clause occurrences with multiplicity. -/
noncomputable def sdpObjective (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0)
    (Y : Matrix (Option (Fin F.1)) (Option (Fin F.1)) ℝ) : ℝ :=
  ∑ k : Fin F.2.1.length, (w k : ℝ) * clauseScore F.1 Y (F.2.1.get k)

/-- Replace each sign product by the inner product of vectors in dimension `F.1 + 1`. -/
noncomputable def vectorObjective (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0)
    (v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1))) : ℝ :=
  sdpObjective F w (Matrix.gram ℝ v)

/-- Feasible objective values for unit vectors, including a unit reference vector. -/
noncomputable def relaxationValues (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : Set ℝ :=
  {z | ∃ v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1)),
    (∀ i, ‖v i‖ = 1) ∧ vectorObjective F w v = z}

/-- The semidefinite relaxation optimum `Z_SDP`. -/
noncomputable def relaxationValue (F : MaxTwoSatInstance)
    (w : Fin F.2.1.length → ℝ≥0) : ℝ :=
  sSup (relaxationValues F w)

/-- An ε-optimal family is feasible and has objective at least `Z_SDP - ε`. -/
def EpsilonOptimal (F : MaxTwoSatInstance) (w : Fin F.2.1.length → ℝ≥0)
    (ε : ℝ) (v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1))) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ relaxationValue F w - ε ≤ vectorObjective F w v

/-- The semidefinite relaxation of weighted MAX-2SAT: the signed-pair objective exactly
encodes satisfied weight when signs are in `{−1, 1}` and truth means agreement with the
reference; replacing products by inner products of unit vectors in `ℝ^(n+1)` gives an
attained optimum upper-bounding the maximum satisfied weight. `EpsilonOptimal` records
unit feasibility and objective at least this optimum minus ε.

Weights are nonnegative and indexed by clause occurrence. `WellFormed F` supplies the
finite variable bounds and clause lengths at most two. Empty clauses score zero; repeated
literals and repeated clauses retain the repository's list semantics. Unary scores use
`(1 ± Y₀ᵢ)/2`; binary scores use half of each such reference term and one
`(1 ± Yᵢⱼ)/4`, so all coefficients are nonnegative. The decision threshold in `F` does
not affect this optimization objective.

Source: M. X. Goemans and D. P. Williamson, "Improved Approximation Algorithms for
Maximum Cut and Satisfiability Problems Using Semidefinite Programming", Journal of the
ACM 42(6) (1995), 1115–1145, §7.2.1, pp. 1133–1135, programs (Q′), (SAT), and (P′). -/
theorem_wanted semidefinite_relaxation_isGreatest_and_upper_bound
    (F : MaxTwoSatInstance) (hF : WellFormed F) (w : Fin F.2.1.length → ℝ≥0) :
    (∀ (y : Option (Fin F.1) → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1),
      sdpObjective F w (fun i j => y i * y j) = satisfiedWeight F w (signAssignment F y)) ∧
    IsGreatest (relaxationValues F w) (relaxationValue F w) ∧
    maximumSatisfiedWeight F w ≤ relaxationValue F w

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation
