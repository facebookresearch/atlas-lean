/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/UniformSparsestCut.lean` in openai/math,
revision `3344da59991ed94f9ba711217b29c1d760badfa6` (the definitions `Capacity`, `pairSum`,
`cutRatio`, `OPT`, `NegativeType`, `Feasible` and `glValue`).
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Uniform sparsest cut and its Goemans–Linial relaxation

For a symmetric nonnegative capacity matrix `C` of order `n` with zero diagonal, `cutRatio C B`
is the capacity leaving the cut `B` divided by the number `|B| * (n - |B|)` of unordered pairs it
separates, and `OPT C` is its infimum over nonempty proper cuts: every unordered pair carries unit
demand. The Goemans–Linial semidefinite relaxation `glValue C` minimizes the capacity-weighted
sum over unordered pairs of a matrix of squared Euclidean distances that satisfies all triangle
inequalities (`NegativeType`), normalized so that its own sum over unordered pairs is one
(`Feasible`).

Below order two both infima are over empty sets, so `OPT C` and `glValue C` are `0` there.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.UniformSparsestCut

open scoped BigOperators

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
divided by `|B| * (n - |B|)`. It is `0` for the empty and the full cut, where that product is
zero. -/
noncomputable def cutRatio {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ℝ :=
  (∑ i ∈ B, ∑ j ∈ Bᶜ, C.cap i j) /
    ((B.card : ℝ) * ((n : ℝ) - (B.card : ℝ)))

/-- The uniform sparsest-cut optimum: the infimum of `cutRatio` over nonempty
proper subsets. For `n < 2` there is no such subset, and the infimum of the empty set is `0`. -/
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
pair sum over feasible `d`. For `n < 2` every pair sum is `0`, so no `d` is feasible and the
value is the infimum `0` of the empty set. -/
noncomputable def glValue {n : ℕ} (C : Capacity n) : ℝ :=
  sInf {r | ∃ d : Fin n → Fin n → ℝ, Feasible d ∧
    r = pairSum (fun i j => C.cap i j * d i j)}

end Cslib.Algorithms.Lean.UniformSparsestCut
