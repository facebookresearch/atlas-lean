/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Hautus rank conditions are necessary for stabilizability and detectability

Let `A ∈ ℝ^{n×n}`, `B ∈ ℝ^{n×m}` and `C ∈ ℝ^{p×n}` be the matrices of the continuous-time system
`ẋ = A x + B u`, `y = C x`. A real square matrix is Hurwitz (`Matrix.IsHurwitz`) when every
complex eigenvalue has negative real part. If some `F ∈ ℝ^{m×n}` makes `A + B F` Hurwitz, then
`rank [λ I - A, B] = n` for every `λ ∈ ℂ` with `Re λ ≥ 0`; if some `L ∈ ℝ^{n×p}` makes `A + L C`
Hurwitz, then `rank [λ I - A; C] = n` for every such `λ`. These are the necessity halves of the
Hautus tests for stabilizability and detectability.

Both follow from a statement about a single `λ ∈ ℂ`: if `λ` is not an eigenvalue of `A + B F`, then
`rank [λ I - A, B] = n`. Indeed a nonzero complex row vector `w` with `w [λ I - A, B] = 0`
satisfies `w (A + B F) = λ w`. The dual statement for `A + L C` and `[λ I - A; C]` follows by
transposition, since a matrix and its transpose have the same rank and the same eigenvalues.

## Main results

* `MathlibExt.Analysis.Control.rank_fromCols_eq_of_notMem_spectrum_add_mul`: if `λ` is not an
  eigenvalue of `A + B F`, then `rank [λ I - A, B] = n`.
* `MathlibExt.Analysis.Control.rank_fromRows_eq_of_notMem_spectrum_add_mul`: if `λ` is not an
  eigenvalue of `A + L C`, then `rank [λ I - A; C] = n`.
* `MathlibExt.Analysis.Control.rank_fromCols_eq_of_isHurwitz_add_mul`: if `A + B F` is Hurwitz,
  then `rank [λ I - A, B] = n` whenever `Re λ ≥ 0`.
* `MathlibExt.Analysis.Control.rank_fromRows_eq_of_isHurwitz_add_mul`: if `A + L C` is Hurwitz,
  then `rank [λ I - A; C] = n` whenever `Re λ ≥ 0`.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed. (Lemma/Exercise 3.3.10, p. 95; Theorem 13, p. 186; Proposition 5.5.6, p. 213;
  Lemma 7.1.2, p. 318)][sontag1998mathematical]
-/

open Matrix

@[expose] public section

namespace MathlibExt.Analysis.Control

variable {n m p : ℕ}

/-- A nonzero complex row vector `w` with `w (μ I - A) = 0` and `w B = 0` is a left eigenvector of
`A + B F` with eigenvalue `μ`, for every `F`, so `μ` lies in the spectrum of `A + B F`. -/
private theorem mem_spectrum_add_mul_of_vecMul_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (F : Matrix (Fin m) (Fin n) ℝ) {μ : ℂ} {w : Fin n → ℂ}
    (hw : w ≠ 0) (hA : w ᵥ* (μ • 1 - A.map (algebraMap ℝ ℂ)) = 0)
    (hB : w ᵥ* B.map (algebraMap ℝ ℂ) = 0) :
    μ ∈ spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]
  refine exists_vecMul_eq_zero_iff.1 ⟨w, hw, ?_⟩
  rw [Matrix.map_add _ (map_add (algebraMap ℝ ℂ)), Matrix.map_mul, sub_add_eq_sub_sub,
    vecMul_sub, hA, ← vecMul_vecMul, hB, zero_vecMul, sub_zero]

/-- **The Hautus rank is full away from the closed-loop eigenvalues.** Let `A ∈ ℝ^{n×n}`,
`B ∈ ℝ^{n×m}`, `F ∈ ℝ^{m×n}` and `λ ∈ ℂ`, and suppose that `λ` is not an eigenvalue of `A + B F`:
it is not in the spectrum of `A + B F` mapped entrywise into `ℂ`. Then `rank [λ I - A, B] = n`.
Here `[λ I - A, B]` is the complex `n × (n + m)` block matrix `Matrix.fromCols (λ • 1 - A) B`, with
`A` and `B` mapped entrywise into `ℂ`, and the rank is `Matrix.rank` over `ℂ`. The dimensions `n`
and `m` may be zero.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998 (Theorem 13, p. 186, with
Lemma/Exercise 3.3.10, p. 95)][sontag1998mathematical]. The first half of the proof of Theorem 13
shows that the uncontrollable part $\chi_u$ of the characteristic polynomial of $A$ divides the
characteristic polynomial of $A + BF$ for every $F$, and Lemma/Exercise 3.3.10 identifies the roots
of $\chi_u$ as the $\lambda$ with $\operatorname{rank}[\lambda I - A, B] < n$. -/
theorem rank_fromCols_eq_of_notMem_spectrum_add_mul {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin m) (Fin n) ℝ} {μ : ℂ}
    (h : μ ∉ spectrum ℂ ((A + B * F).map (algebraMap ℝ ℂ))) :
    (fromCols (μ • 1 - A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))).rank = n := by
  suffices hli : LinearIndependent ℂ
      (fromCols (μ • 1 - A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))).row by
    simpa using hli.rank_matrix
  rw [← vecMul_injective_iff, ← coe_vecMulLinear, injective_iff_map_eq_zero]
  intro w hw
  rw [vecMulLinear_apply] at hw
  have hA : w ᵥ* (μ • 1 - A.map (algebraMap ℝ ℂ)) = 0 := funext fun j => by
    simpa only [vecMul_fromCols, Sum.elim_inl, Pi.zero_apply] using congrFun hw (Sum.inl j)
  have hB : w ᵥ* B.map (algebraMap ℝ ℂ) = 0 := funext fun j => by
    simpa only [vecMul_fromCols, Sum.elim_inr, Pi.zero_apply] using congrFun hw (Sum.inr j)
  by_contra hw0
  exact h (mem_spectrum_add_mul_of_vecMul_eq_zero A B F hw0 hA hB)

/-- **The dual Hautus rank is full away from the closed-loop eigenvalues.** Let `A ∈ ℝ^{n×n}`,
`C ∈ ℝ^{p×n}`, `L ∈ ℝ^{n×p}` and `λ ∈ ℂ`, and suppose that `λ` is not an eigenvalue of `A + L C`:
it is not in the spectrum of `A + L C` mapped entrywise into `ℂ`. Then `rank [λ I - A; C] = n`.
Here `[λ I - A; C]` is the complex `(n + p) × n` block matrix `Matrix.fromRows (λ • 1 - A) C`, with
`λ I - A` above `C` and `A` and `C` mapped entrywise into `ℂ`, and the rank is `Matrix.rank` over
`ℂ`. The dimensions `n` and `p` may be zero.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998 (Theorem 13, p. 186, with
Lemma/Exercise 3.3.10, p. 95, for the transposed pair)][sontag1998mathematical]. -/
theorem rank_fromRows_eq_of_notMem_spectrum_add_mul {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ} {μ : ℂ}
    (h : μ ∉ spectrum ℂ ((A + L * C).map (algebraMap ℝ ℂ))) :
    (fromRows (μ • 1 - A.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ))).rank = n := by
  have hT : μ ∉ spectrum ℂ ((Aᵀ + Cᵀ * Lᵀ).map (algebraMap ℝ ℂ)) := by
    rwa [← transpose_mul, ← transpose_add, transpose_map, spectrum_transpose]
  rw [← rank_transpose, transpose_fromRows, transpose_sub, transpose_smul, transpose_one,
    ← transpose_map, ← transpose_map]
  exact rank_fromCols_eq_of_notMem_spectrum_add_mul hT

/-- **The Hautus condition is necessary for stabilizability.** Let `A ∈ ℝ^{n×n}`,
`B ∈ ℝ^{n×m}` and `F ∈ ℝ^{m×n}` be such that `A + B F` is Hurwitz (`Matrix.IsHurwitz`: every
complex eigenvalue of `A + B F` has negative real part). Then `rank [λ I - A, B] = n` for every
`λ ∈ ℂ` with `Re λ ≥ 0`. Here `[λ I - A, B]` is the complex `n × (n + m)` block matrix
`Matrix.fromCols (λ • 1 - A) B`, with `A` and `B` mapped entrywise into `ℂ`, and the rank is
`Matrix.rank` over `ℂ`. The dimensions `n` and `m` may be zero.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998 (Proposition 5.5.6, equivalence of parts 3
and 4, p. 213, with Lemma/Exercise 3.3.10, p. 95)][sontag1998mathematical]. Lemma/Exercise 3.3.10
identifies the roots of the uncontrollable part $\chi_u$ of the characteristic polynomial of $A$ as
the $\lambda$ with $\operatorname{rank}[\lambda I - A, B] < n$. -/
theorem rank_fromCols_eq_of_isHurwitz_add_mul {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {F : Matrix (Fin m) (Fin n) ℝ} (hF : (A + B * F).IsHurwitz)
    {μ : ℂ} (hμ : 0 ≤ μ.re) :
    (fromCols (μ • 1 - A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))).rank = n :=
  rank_fromCols_eq_of_notMem_spectrum_add_mul fun h => not_lt.2 hμ (hF μ h)

/-- **The Hautus condition is necessary for detectability.** Let `A ∈ ℝ^{n×n}`,
`C ∈ ℝ^{p×n}` and `L ∈ ℝ^{n×p}` be such that `A + L C` is Hurwitz (`Matrix.IsHurwitz`: every
complex eigenvalue of `A + L C` has negative real part). Then `rank [λ I - A; C] = n` for every
`λ ∈ ℂ` with `Re λ ≥ 0`. Here `[λ I - A; C]` is the complex `(n + p) × n` block matrix
`Matrix.fromRows (λ • 1 - A) C`, with `λ I - A` above `C` and `A` and `C` mapped entrywise into
`ℂ`, and the rank is `Matrix.rank` over `ℂ`. The dimensions `n` and `p` may be zero.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998 (Lemma 7.1.2 and the Hautus condition
stated after it, p. 318, with Proposition 5.5.6, p. 213)][sontag1998mathematical]. -/
theorem rank_fromRows_eq_of_isHurwitz_add_mul {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ} (hL : (A + L * C).IsHurwitz)
    {μ : ℂ} (hμ : 0 ≤ μ.re) :
    (fromRows (μ • 1 - A.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ))).rank = n :=
  rank_fromRows_eq_of_notMem_spectrum_add_mul fun h => not_lt.2 hμ (hL μ h)

end MathlibExt.Analysis.Control
