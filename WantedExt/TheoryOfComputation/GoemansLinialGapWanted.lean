/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Goemans–Linial gap for uniform sparsest cut

The Goemans–Linial semidefinite relaxation of uniform sparsest cut has an
integrality gap growing like `√(log n) / (log log n)³` along a sequence of
instances: the integral optimum over that of the relaxation, with unit demands
on every unordered pair and squared Euclidean distances satisfying the triangle
inequalities, is eventually at least `c * √(log n) / (log log n)³` for one
absolute `c > 0`.
-/

@[expose] public section

namespace Cslib.GoemansLinialGapWanted

open scoped BigOperators
open Filter

/-- A symmetric nonnegative real capacity matrix of order `n` with zero diagonal. -/
structure Capacity (n : ℕ) where
  /-- The capacity of the ordered pair `(i, j)`. -/
  cap : Fin n → Fin n → ℝ
  /-- Capacities are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ cap i j
  /-- The matrix is symmetric. -/
  symm : ∀ i j, cap i j = cap j i
  /-- The diagonal is zero. -/
  diagonal : ∀ i, cap i i = 0

/-- Sum of `f` over unordered index pairs `i < j`. -/
def pairSum {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

/-- The uniform sparsest-cut ratio of the cut `B`: the directed crossing capacity
divided by `|B| * (n - |B|)`. -/
noncomputable def cutRatio {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ℝ :=
  (∑ i ∈ B, ∑ j ∈ Bᶜ, C.cap i j) /
    ((B.card : ℝ) * ((n : ℝ) - (B.card : ℝ)))

/-- The uniform sparsest-cut optimum: the infimum of `cutRatio` over nonempty
proper subsets. -/
noncomputable def OPT {n : ℕ} (C : Capacity n) : ℝ :=
  sInf {r | ∃ B : Finset (Fin n), B.Nonempty ∧ B ≠ Finset.univ ∧ r = cutRatio C B}

/-- A matrix of squared Euclidean distances satisfying all triangle inequalities:
`d i j = ‖x i - x j‖²` for points `x i` in `ℝⁿ`, and
`d i k ≤ d i j + d j k` for all `i, j, k`. -/
def NegativeType {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop :=
  (∃ x : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, d i j = ‖x i - x j‖ ^ 2) ∧
  ∀ i j k, d i k ≤ d i j + d j k

/-- Feasible Goemans–Linial solutions: negative-type matrices normalized by
`pairSum d = 1`. -/
def Feasible {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop :=
  NegativeType d ∧ pairSum d = 1

/-- The Goemans–Linial relaxation value: the infimum of the capacity-weighted
pair sum over feasible `d`. -/
noncomputable def glValue {n : ℕ} (C : Capacity n) : ℝ :=
  sInf {r | ∃ d : Fin n → Fin n → ℝ, Feasible d ∧
    r = pairSum (fun i j => C.cap i j * d i j)}

/-- **Goemans–Linial gap for uniform sparsest cut.** There is an absolute constant
`c > 0` and capacities `C j` of orders `n j ≥ 2` with `n j → ∞` and positive
Goemans–Linial value, such that eventually the ratio of the uniform sparsest-cut
optimum to the Goemans–Linial value satisfies
`OPT (C j) / glValue (C j) ≥ c * √(log n j) / (log (log n j))³`.

The cut ratio sums over directed crossing pairs and every unordered pair carries
unit demand, following the cited source.

Sources: the comparator statement `OAI.UniformSparsestCut.mainGap`
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformSparsestCut.lean)
and its scope note
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/117.md),
for the paper *Near-square-root logarithmic integrality gaps for uniform
sparsest cut*. -/
public theorem_wanted goemansLinialGap_wanted :
    ∃ c : ℝ, 0 < c ∧
      ∃ n : ℕ → ℕ, ∃ C : (j : ℕ) → Capacity (n j),
        (∀ j, 2 ≤ n j) ∧
        Tendsto n atTop atTop ∧
        (∀ j, 0 < glValue (C j)) ∧
        ∀ᶠ j in atTop,
          c * Real.sqrt (Real.log (n j : ℝ)) / (Real.log (Real.log (n j : ℝ))) ^ 3 ≤
            OPT (C j) / glValue (C j)

end Cslib.GoemansLinialGapWanted
