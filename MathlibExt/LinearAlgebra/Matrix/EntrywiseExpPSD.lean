/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/LinearAlgebra/EntrywiseExpPSD.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `posSemidef_map_exp` (manifest
`manifests/problems/posSemidef_map_exp.toml`, rev 1, submitted by Kim Morrison).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an "AS IS"
basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations. lean-eval ships no NOTICE file.

The adapted portion is the statement of `posSemidef_map_exp`. ATLAS recorded it as a wanted
statement, and subsequently moved it to this module, in the namespace below, and supplied the
proof.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The entrywise exponential of a positive semidefinite matrix

Applying the real exponential function to every entry of a real positive semidefinite matrix
gives a positive semidefinite matrix. Each entry is the sum of its exponential series, so the
quadratic form of the entrywise exponential is the sum of the series whose `k`-th term is
`1 / k!` times the quadratic form of the `k`-th entrywise power of the matrix. Each entrywise
power is positive semidefinite by the Schur product theorem (`Matrix.PosSemidef.hadamard`),
so every term of the series is nonnegative.
-/

@[expose] public section

namespace Matrix.PosSemidef

open Nat

/-- **Entrywise exponential of a positive semidefinite matrix, any index set.** Let $I$ be any
set and let $A = (a_{ij})_{i, j \in I}$ be a real matrix that is positive semidefinite: $A$ is
symmetric and $\sum_{i, j} x_i a_{ij} x_j \ge 0$ for every real family $(x_i)_{i \in I}$ with
finitely many nonzero terms. Then the matrix $(e^{a_{ij}})_{i, j \in I}$, obtained by applying
the exponential function to each entry of $A$, is positive semidefinite in the same sense.

Source: A. Khare, *Smooth entrywise positivity preservers, a Horn–Loewner master theorem, and
symmetric function identities*, Trans. Amer. Math. Soc. 375 (2022), 2217–2236, §1.1
(arXiv:1809.01823v4, p. 2), recalling an observation of Pólya and Szegő (states, for every
$n \ge 1$, that a power series with nonnegative coefficients, applied entrywise, preserves positive
semidefiniteness of $n \times n$ matrices with entries in a domain $I = (a, b)$ or $[a, b)$,
$0 \le a < b \le \infty$, on which it converges; for the exponential function, the case of
nonnegative entries). The source does not state the case of matrices with negative entries, nor of
an empty or infinite index set. -/
public theorem map_exp {n : Type*} {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (A.map Real.exp).PosSemidef := by
  -- It suffices to treat the finite principal submatrices.
  refine posSemidef_iff_submatrix_finset.mpr fun s => ?_
  rw [submatrix_map]
  suffices key : ∀ {m : Type _} [Fintype m] {A : Matrix m m ℝ}, A.PosSemidef →
      (A.map Real.exp).PosSemidef from key (hA.submatrix _)
  intro m _ A hA
  -- Every entrywise power of `A` is positive semidefinite, by the Schur product theorem.
  have hpow : ∀ k : ℕ, (A.map (· ^ k)).PosSemidef := by
    intro k
    induction k with
    | zero =>
      have h : A.map (· ^ 0) = vecMulVec (fun _ : m => (1 : ℝ)) (star fun _ : m => (1 : ℝ)) := by
        ext i j
        simp [vecMulVec_apply]
      rw [h]
      exact posSemidef_vecMulVec_self_star _
    | succ k ih =>
      have h : A.map (· ^ (k + 1)) = A.map (· ^ k) ⊙ A := by
        ext i j
        simp [hadamard_apply, pow_succ]
      rw [h]
      exact ih.hadamard hA
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.map _ fun _ => rfl) fun x => ?_
  -- Expand each entry in its exponential series.
  have hentry : ∀ i j, HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * (x i * (A i j ^ k * x j)))
      (x i * (Real.exp (A i j) * x j)) := by
    intro i j
    have hexp : HasSum (fun k : ℕ => A i j ^ k / k !) (Real.exp (A i j)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (A i j)
    convert hexp.mul_left (x i * x j) using 1
    · ext k
      ring
    · ring
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
    hasSum_sum fun j (_ : j ∈ Finset.univ) => hentry i j
  have h1 : star x ⬝ᵥ (A.map Real.exp *ᵥ x) = ∑ i, ∑ j, x i * (Real.exp (A i j) * x j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  refine hsum.nonneg fun k => ?_
  have h2 : ∑ i, ∑ j, (k ! : ℝ)⁻¹ * (x i * (A i j ^ k * x j)) =
      (k ! : ℝ)⁻¹ * (star x ⬝ᵥ (A.map (· ^ k) *ᵥ x)) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h2]
  exact mul_nonneg (by positivity) ((hpow k).dotProduct_mulVec_nonneg x)

end Matrix.PosSemidef

namespace MathlibExt.LinearAlgebra.Matrix.EntrywiseExpPSD

-- The finiteness and decidability assumptions are kept as in the original statement;
-- `Matrix.PosSemidef.map_exp` states the result without them.
set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- **Entrywise exponential of a positive semidefinite matrix.** Let $A = (a_{ij})$ be a real
square matrix whose rows and columns are indexed by a finite set, and suppose that $A$ is positive
semidefinite. Then the matrix $(e^{a_{ij}})$, obtained by applying the exponential function to
each entry of $A$, is positive semidefinite.

Source: A. Khare, *Smooth entrywise positivity preservers, a Horn–Loewner master theorem, and
symmetric function identities*, Trans. Amer. Math. Soc. 375 (2022), 2217–2236, §1.1
(arXiv:1809.01823v4, p. 2), recalling an observation of Pólya and Szegő (states, for every
$n \ge 1$, that a power series with nonnegative coefficients, applied entrywise, preserves positive
semidefiniteness of $n \times n$ matrices with entries in a domain $I = (a, b)$ or $[a, b)$,
$0 \le a < b \le \infty$, on which it converges; for the exponential function, the case of
nonnegative entries). The source does not state the case of matrices with negative entries, nor of
the empty index set. -/
@[nolint unusedArguments]
public theorem posSemidef_map_exp
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (A.map Real.exp).PosSemidef :=
  hA.map_exp

end MathlibExt.LinearAlgebra.Matrix.EntrywiseExpPSD
