/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Tree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

namespace BilinearSystemsWanted

/-- A bilinear operation on real coordinate vectors and its starting vector. -/
structure System (d : ℕ) where
  mul : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  start : Fin d → ℝ

/-- Coefficients of the bilinear operation in the standard coordinate basis. -/
noncomputable def coefficient {d : ℕ} (S : System d) (i j k : Fin d) : ℝ :=
  S.mul (Pi.single i 1) (Pi.single j 1) k

/-- Leaves are copies of the starting vector; internal nodes apply the operation. -/
def evaluate {d : ℕ} (S : System d) : BinaryTree Unit → (Fin d → ℝ)
  | .nil => S.start
  | .node _ left right => S.mul (evaluate S left) (evaluate S right)

/-- All vectors obtained by bracketings of exactly `n` starting vectors. -/
def combinations {d : ℕ} (S : System d) (n : ℕ) : Set (Fin d → ℝ) :=
  {v | ∃ t : BinaryTree Unit, t.numLeaves = n ∧ evaluate S t = v}

/-- Scalar entries of all combinations of size `n`. -/
def entries {d : ℕ} (S : System d) (n : ℕ) : Set ℝ :=
  {a | ∃ v ∈ combinations S n, ∃ k : Fin d, v k = a}

/-- The largest entry, interpreted for positive sizes and positive dimension. -/
noncomputable def maximumEntry {d : ℕ} (S : System d) (n : ℕ) : ℝ :=
  sSup (entries S n)

/-- The roots for sizes `1, 2, …`; shifting the index does not change the limsup. -/
noncomputable def rootSequence {d : ℕ} (S : System d) (n : ℕ) : ℝ :=
  maximumEntry S (n + 1) ^ (1 / ((n + 1 : ℕ) : ℝ))

/-- Growth rate in the nonnegative setting. -/
noncomputable def growthRate {d : ℕ} (S : System d) : ℝ :=
  Filter.limsup (rootSequence S) Filter.atTop

/-- Both the coefficients and the starting vector have nonnegative entries. -/
def Nonnegative {d : ℕ} (S : System d) : Prop :=
  (∀ i j k, 0 ≤ coefficient S i j k) ∧ (∀ k, 0 ≤ S.start k)

/-- The positive setting strengthens only the starting vector's positivity. -/
def Positive {d : ℕ} (S : System d) : Prop :=
  Nonnegative S ∧ ∀ k, 0 < S.start k

/-- The rational data setting used for algorithmic questions. -/
def RationalData {d : ℕ} (S : System d) : Prop :=
  (∀ i j k, ∃ q : ℚ, coefficient S i j k = (q : ℝ)) ∧
    (∀ k, ∃ q : ℚ, S.start k = (q : ℝ))

/-- Some combination of a positive number of starting vectors is zero. -/
def ProducesZero {d : ℕ} (S : System d) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (0 : Fin d → ℝ) ∈ combinations S n

/-- Bilinear systems, their combinations, and their growth rate, as in Vuong Bui,
"Growth of bilinear maps III: Decidability", Theoretical Computer Science 1056
(2025), article 115515, doi:10.1016/j.tcs.2025.115515; arXiv:2201.09850v3,
Section 1, https://arxiv.org/abs/2201.09850v3.

The dimension is positive so that a largest entry has a nonempty coordinate set.
Every binary bracketing is included, with `n` leaves and `n - 1` applications.
The maxima are attained; in the nonnegative setting their roots are bounded,
so the real limsup defines a finite nonnegative growth rate. In the positive
setting this root sequence converges to that rate. Rationality characterizes
the algorithmic data setting and does not restrict the real-valued result.
Zero production means that some positive-size bracketing evaluates to zero. -/
theorem_wanted bilinear_systems_growth_rate {d : ℕ} (hd : 0 < d) (S : System d) :
    (∀ (x y : Fin d → ℝ) (k : Fin d),
      S.mul x y k = ∑ i : Fin d, ∑ j : Fin d, coefficient S i j k * x i * y j) ∧
    (∀ n : ℕ, 0 < n →
      (combinations S n).Finite ∧ (combinations S n).Nonempty ∧
      (∀ t : BinaryTree Unit, t.numLeaves = n → t.numNodes = n - 1) ∧
      IsGreatest (entries S n) (maximumEntry S n)) ∧
    (RationalData S ↔
      ∃ (c : Fin d → Fin d → Fin d → ℚ) (s : Fin d → ℚ),
        (∀ i j k, coefficient S i j k = (c i j k : ℝ)) ∧
        (∀ k, S.start k = (s k : ℝ))) ∧
    (ProducesZero S ↔ ∃ t : BinaryTree Unit, evaluate S t = 0) ∧
    (Nonnegative S →
      BddAbove (Set.range (rootSequence S)) ∧
      0 ≤ growthRate S ∧
      growthRate S = Filter.limsup (rootSequence S) Filter.atTop ∧
      (Positive S → Filter.Tendsto (rootSequence S) Filter.atTop
        (nhds (growthRate S))))

end BilinearSystemsWanted
