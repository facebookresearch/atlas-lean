/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/AlternatingSignMatrix.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `alternating_sign_matrix_count` (manifest
`manifests/problems/alternating_sign_matrix_count.toml`, rev 1, submitted by Kim Morrison).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an "AS IS"
basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations. lean-eval ships no NOTICE file.

The adapted portions are `rowPartialSum`, `colPartialSum`, `IsZeroOrOne`,
`IsAlternatingSignMatrix`, `ASMatrix` and `robbinsProduct`. ATLAS placed these declarations in the
namespace below, recorded them with the theorem `alternating_sign_matrix_count` as a wanted
statement, and subsequently moved the declarations to this module and supplied the proof.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrixWanted
namespace Combinatorics.AlternatingSignMatrix

/-!
# Alternating sign matrices and the six-vertex partition function

This file holds the definitions of alternating sign matrices and of the Robbins product, and
the partition function of the six-vertex model with domain-wall boundary conditions, written as
a weighted sum over alternating sign matrices.

For an alternating sign matrix `A`, the state of the horizontal edge to the left of cell
`(i, j)` is the partial row sum `∑_{k < j} A i k`, and the state of the vertical edge above it
is the partial column sum `∑_{k < i} A k j`; both are `0` or `1`. The weight of cell `(i, j)`
with row parameter `x` and column parameter `y` is
* `(q ^ 2 - q⁻¹ ^ 2) * x` if `A i j = 1`,
* `(q ^ 2 - q⁻¹ ^ 2) * y` if `A i j = -1`,
* `q * x - q⁻¹ * y` if `A i j = 0` and the two edge states agree,
* `q * y - q⁻¹ * x` if `A i j = 0` and the two edge states differ.
The inverse `q⁻¹` is passed as a separate argument `qinv`, so that the definition makes sense
in every commutative ring; results assume `q * qinv = 1`.

## References

* G. Kuperberg, *Another proof of the alternating-sign matrix conjecture*, Int. Math. Res. Not.
  1996, no. 3, 139–150.
-/

open Matrix
open scoped BigOperators

set_option linter.dupNamespace false in
/-- **Row partial sums of a matrix.** For an $n \times n$ integer matrix $A$ and indices
$i, k \in \{0, \dots, n-1\}$, the row partial sum of $A$ at $(i, k)$ is the sum of the entries of
row $i$ in columns $0$ through $k$, that is, $\sum_{j \le k} A_{ij}$. -/
def rowPartialSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i k : Fin n) : ℤ :=
  Finset.sum (Finset.univ.filter (fun j : Fin n => j ≤ k)) (fun j => A i j)

set_option linter.dupNamespace false in
/-- **Column partial sums of a matrix.** For an $n \times n$ integer matrix $A$ and indices
$j, k \in \{0, \dots, n-1\}$, the column partial sum of $A$ at $(j, k)$ is the sum of the entries
of column $j$ in rows $0$ through $k$, that is, $\sum_{i \le k} A_{ij}$. -/
def colPartialSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j k : Fin n) : ℤ :=
  Finset.sum (Finset.univ.filter (fun i : Fin n => i ≤ k)) (fun i => A i j)

set_option linter.dupNamespace false in
/-- **Integers equal to zero or one.** An integer $a$ is zero or one when $a = 0$ or $a = 1$. These
are the values allowed for the partial sums of an alternating sign matrix. -/
def IsZeroOrOne (a : ℤ) : Prop := a = 0 ∨ a = 1

set_option linter.dupNamespace false in
/-- **Alternating sign matrices.** An $n \times n$ integer matrix $A$ is an alternating sign matrix
when every entry of $A$ is $-1$, $0$ or $1$; for all indices $i, k$ the row partial sum
$\sum_{j \le k} A_{ij}$ is $0$ or $1$; for all indices $j, k$ the column partial sum
$\sum_{i \le k} A_{ij}$ is $0$ or $1$; every row of $A$ sums to $1$; and every column of $A$
sums to $1$. -/
def IsAlternatingSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
  (∀ i k, IsZeroOrOne (rowPartialSum A i k)) ∧
  (∀ j k, IsZeroOrOne (colPartialSum A j k)) ∧
  (∀ i, ∑ j, A i j = 1) ∧
  (∀ j, ∑ i, A i j = 1)

set_option linter.dupNamespace false in
/-- **Alternating sign matrices of size $n$.** For a natural number $n$, this is the collection of
all $n \times n$ integer matrices that are alternating sign matrices. -/
abbrev ASMatrix (n : ℕ) :=
  { A : Matrix (Fin n) (Fin n) ℤ // IsAlternatingSignMatrix A }

set_option linter.dupNamespace false in
/-- **The Robbins product.** For a natural number $n$, the Robbins product is the rational number
$$\prod_{k=0}^{n-1} \frac{(3k+1)!}{(n+k)!},$$
an empty product, equal to $1$, when $n = 0$. -/
def robbinsProduct (n : ℕ) : ℚ :=
  Finset.prod (Finset.range n)
    (fun k => (Nat.factorial (3 * k + 1) : ℚ) / (Nat.factorial (n + k) : ℚ))

end Combinatorics.AlternatingSignMatrix

end MathlibExt.Combinatorics.AlternatingSignMatrixWanted

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix

/-- **Finiteness of alternating sign matrices.** For every natural number $n$, the type
`ASMatrix n` of $n \times n$ alternating sign matrices is finite. -/
instance instFiniteASMatrix (n : ℕ) : Finite (ASMatrix n) := by
  refine Finite.of_injective
    (fun A : ASMatrix n => fun i j => (⟨A.1 i j, ?_⟩ : Set.Icc (-1 : ℤ) 1)) ?_
  · rcases A.2.1 i j with h | h | h <;> simp [h]
  · intro A B h
    apply Subtype.ext
    funext i j
    have := congrFun (congrFun h i) j
    simpa using congrArg Subtype.val this

/-- **Alternating sign matrices as a finite type.** For every natural number $n$, the
noncomputable `Fintype` structure on `ASMatrix n` given by its finiteness (`instFiniteASMatrix`).
-/
noncomputable instance instFintypeASMatrix (n : ℕ) : Fintype (ASMatrix n) :=
  Fintype.ofFinite _

/-- **Edge state left of a cell.** For an $n \times n$ integer matrix $A$ and indices
$i, j \in \{0, \dots, n-1\}$, the state of the horizontal edge to the left of cell $(i, j)$ is the
integer $\sum_{k < j} A_{ik}$. -/
def leftState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), A i k

/-- **Edge state above a cell.** For an $n \times n$ integer matrix $A$ and indices
$i, j \in \{0, \dots, n-1\}$, the state of the vertical edge above cell $(i, j)$ is the integer
$\sum_{k < i} A_{kj}$. -/
def upState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < i), A k j

/-- **Six-vertex weight of a cell.** For elements $q, \bar q, x, y$ of a commutative ring $R$
(no relation between $q$ and $\bar q$ is assumed; results use $\bar q = q^{-1}$), an
$n \times n$ integer matrix $A$ and indices $i, j$, the weight is $(q^2 - \bar q^2)x$ if
$A_{ij} = 1$; $(q^2 - \bar q^2)y$ if $A_{ij} = -1$; otherwise $qx - \bar q y$ when
`leftState A i j = upState A i j`, and $qy - \bar q x$ when they differ. -/
def vertexWeight {R : Type*} [CommRing R] (q qinv x y : R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : R :=
  if A i j = 1 then (q ^ 2 - qinv ^ 2) * x
  else if A i j = -1 then (q ^ 2 - qinv ^ 2) * y
  else if leftState A i j = upState A i j then q * x - qinv * y
  else q * y - qinv * x

/-- **Six-vertex partition function with domain-wall boundary conditions.** For elements
$q, \bar q$ of a commutative ring $R$ and row and column parameters $x, y \in R^n$, this is
$$Z_n(q, \bar q; x; y) = \sum_{A} \prod_{i, j} w(q, \bar q, x_i, y_j; A, i, j),$$
the sum running over the $n \times n$ alternating sign matrices $A$ and $w$ being
`vertexWeight`. -/
noncomputable def partitionFn {R : Type*} [CommRing R] (q qinv : R) {n : ℕ}
    (x y : Fin n → R) : R :=
  ∑ A : ASMatrix n, ∏ i : Fin n, ∏ j : Fin n, vertexWeight q qinv (x i) (y j) A.1 i j

end MathlibExt.Combinatorics.AlternatingSignMatrix
