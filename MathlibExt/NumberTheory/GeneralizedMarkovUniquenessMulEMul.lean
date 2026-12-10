/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime

/-!
# A product identity for generalized Cohn matrices

Generalized Markov numbers (`IsGenMarkovNumber`), generalized Cohn matrices
(`IsGenCohnMatrix`), and the product identity `IsGenCohnMatrix.mul_E_mul` relating `M * E * M`
and `M⁻¹ * E * M⁻¹` to `(tr M + k) • M + E` and `-(tr M⁻¹ + k) • M⁻¹ + E`.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 3.7.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized Markov number.** Let $k$ be a natural number. A natural number $b$ is a
$k$-generalized Markov number when there are natural numbers $a$ and $c$ such that
$(a, b, c)$ is a $k$-generalized Markov triple.

Since the $k$-generalized Markov equation is symmetric in its three variables, this is the same
as $b$ being an entry, in any position, of some $k$-generalized Markov triple.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 1.2. -/
public def IsGenMarkovNumber (k b : ℕ) : Prop :=
  ∃ a c, IsGenMarkovTriple k a b c

/-- **Coprime witnesses for a generalized Markov number.** A natural number $b$ is a
$k$-generalized Markov number if and only if it is the middle entry of a $k$-generalized
Markov triple $(a,b,c)$ with $b$ coprime to $ac$. -/
public theorem isGenMarkovNumber_iff_exists_coprime_triple {k b : ℕ} :
    IsGenMarkovNumber k b ↔ ∃ a c, IsGenMarkovTriple k a b c ∧ b.Coprime (a * c) := by
  constructor
  · rintro ⟨a, c, ht⟩
    exact ⟨a, c, ht, ht.pairwise_coprime.1.symm.mul_right ht.pairwise_coprime.2.1⟩
  · rintro ⟨a, c, ht, _⟩
    exact ⟨a, c, ht⟩

/-- **Generalized Cohn matrices.** Let $k$ be a natural number. An integer $2 \times 2$ matrix
$P = (p_{ij})$ is a $k$-generalized Cohn matrix if $\det P = 1$, its entry $p_{12}$ is a
$k$-generalized Markov number, and its trace equals $(3 + 3k) p_{12} - k$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Definition 3.1. -/
public def IsGenCohnMatrix (k : ℕ) (P : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  P.det = 1 ∧ ∃ n : ℕ, P 0 1 = n ∧ IsGenMarkovNumber k n ∧ P.trace = (3 + 3 * k) * n - k

/-- **Determinant of a generalized Cohn matrix.** For every natural number $k$,
a $k$-generalized Cohn matrix has determinant one. -/
public theorem IsGenCohnMatrix.det_eq_one {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsGenCohnMatrix k M) : M.det = 1 := h.1

/-- For a $2 \times 2$ integer matrix $N$ with $\det N = 1$ and an integer $e$, let $E$ be the
matrix with entry $e$ in row $2$, column $1$, and zeros elsewhere. Then
$NEN = (n_{12}\,e)N + E$. -/
private theorem mul_E_mul_of_det_eq_one (N : Matrix (Fin 2) (Fin 2) ℤ) (e : ℤ) (hN : N.det = 1) :
    N * !![0, 0; e, 0] * N = (N 0 1 * e) • N + !![0, 0; e, 0] := by
  rw [Matrix.det_fin_two] at hN
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, -zsmul_eq_mul]
  · linear_combination e * hN
  · ring

/-- **A product identity for generalized Cohn matrices.** Let $k$ be a natural number, let $M$
be a $k$-generalized Cohn matrix, and let $E$ be the $2 \times 2$ integer matrix whose only
nonzero entry is $3 + 3k$, in row $2$ and column $1$. Then $MEM = (\operatorname{tr} M + k)M + E$
and $M^{-1} E M^{-1} = -(\operatorname{tr} M^{-1} + k)M^{-1} + E$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemma 3.7. -/
public theorem IsGenCohnMatrix.mul_E_mul {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsGenCohnMatrix k M) :
    M * !![0, 0; 3 + 3 * (k : ℤ), 0] * M =
        (M.trace + (k : ℤ)) • M + !![0, 0; 3 + 3 * (k : ℤ), 0] ∧
      M⁻¹ * !![0, 0; 3 + 3 * (k : ℤ), 0] * M⁻¹ =
        (-(M⁻¹.trace + (k : ℤ))) • M⁻¹ + !![0, 0; 3 + 3 * (k : ℤ), 0] := by
  obtain ⟨hdet, n, hb, -, htr⟩ := hM
  have hkey : M 0 1 * (3 + 3 * (k : ℤ)) = M.trace + (k : ℤ) := by
    rw [hb]
    linear_combination -htr
  have hMinv : M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  have htrInv : M⁻¹.trace = M.trace := by
    rw [hMinv, Matrix.trace_fin_two_of, Matrix.trace_fin_two, add_comm]
  have hdetInv : M⁻¹.det = 1 := by
    rw [Matrix.det_nonsing_inv, hdet, Ring.inverse_one]
  have i01 : M⁻¹ 0 1 = -M 0 1 := by simp [hMinv]
  constructor
  · rw [← hkey]
    exact mul_E_mul_of_det_eq_one M (3 + 3 * (k : ℤ)) hdet
  · rw [htrInv, ← hkey, ← neg_mul, ← i01]
    exact mul_E_mul_of_det_eq_one M⁻¹ (3 + 3 * (k : ℤ)) hdetInv

end

end MetaMathlibExt
