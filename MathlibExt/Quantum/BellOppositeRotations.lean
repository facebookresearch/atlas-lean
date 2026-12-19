/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Bell-pair strategy with opposite local rotations -/

@[expose] public section

namespace BellOppositeRotations

open Matrix Real
open scoped Kronecker

/-- **One-qubit rotation for a real-amplitude Bell experiment.**
At real angle $t$ in radians, the columns are the output amplitudes on input basis states zero
and one. The columns are $(\cos t,\sin t)$ and $(-\sin t,\cos t)$ respectively.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, Theorem 20.16 and proof, pp. 414–415. The strategy uses angles
zero and $\pm\pi/8$; the matrix for every real angle is defined here. -/
noncomputable def rotation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos t, -sin t; sin t, cos t]

/-- **The local real rotation preserves the qubit norm.**
For every real angle $t$ in radians the rotation matrix has orthonormal columns, so it acts on
real amplitudes without changing their Euclidean norm.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, Theorem 20.16, pp. 414–415, uses rotations at $0$ and
$\pm\pi/8$ on a Bell pair. Orthogonality here is verified for every real angle. -/
theorem rotation_orthogonal (t : ℝ) : (rotation t)ᵀ * rotation t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [sin_sq_add_cos_sq t]

/-- **Joint measurement of a rotated Bell pair.**
Start in the normalized two-qubit state $(|00\rangle+|11\rangle)/\sqrt 2$. Rotate the first
qubit through $s$ and the second through $t$, in radians. For output bits $a,b$, return the
squared modulus of the resulting computational-basis amplitude at $(a,b)$. All amplitudes
in this experiment are real; the measurement uses their inclusion in the complex numbers.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, Theorem 20.16, pp. 414–415, for a shared EPR pair and sides
rotating by zero or by $+\pi/8$ for Alice and $-\pi/8$ for Bob. Here $s,t$ are arbitrary real
angle parameters, not random variables. -/
noncomputable def outcomeMass (s t : ℝ) (a b : Fin 2) : ℝ :=
  let bell : Fin 2 × Fin 2 → ℝ := fun z => if z.1 = z.2 then √(1 / 2) else 0
  Complex.normSq (((rotation s ⊗ₖ rotation t) *ᵥ bell) (a, b) : ℝ)

private theorem amp (s t : ℝ) (a b : Fin 2) : outcomeMass s t a b =
    (rotation s a 0 * rotation t b 0 + rotation s a 1 * rotation t b 1) ^ 2 / 2 := by
  unfold outcomeMass
  rw [Complex.normSq_ofReal]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero,
    add_zero, zero_add]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linear_combination (rotation s a 0 * rotation t b 0 + rotation s a 1 * rotation t b 1) ^ 2 * h

/-- **Outcome law in terms of the relative angle.**
For a normalized Bell pair with real planar rotations by $s,t$ on its two qubits, fix a pair of
computational-basis outputs $a,b$. Its probability is $\cos^2(s-t)/2$ for equal bits and
$\sin^2(s-t)/2$ otherwise. In particular, the two outcomes in each parity class are equiprobable.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, proof of Theorem 20.16, pp. 414–415, calculates agreement at
angle differences $0,\pm\pi/8,\pi/4$. Here the full joint law is given for arbitrary angles. -/
theorem outcomeMass_eq (s t : ℝ) (a b : Fin 2) :
    outcomeMass s t a b = (if a = b then cos (s - t) ^ 2 else sin (s - t) ^ 2) / 2 := by
  rw [amp]
  fin_cases a <;> fin_cases b <;> simp [rotation, cos_sub, sin_sub] <;> ring

/-- **Acceptance probability for opposite conditional rotations.**
Two independent uniform question bits $x,y$ select local rotations on the normalized Bell pair:
Alice rotates by $t$ when $x=1$ and Bob by $-t$ when $y=1$, with angle zero otherwise. Accept
when the computational-basis output bits differ exactly in the case $x=y=1$. The probability
sums the accepted joint outcomes for each question pair and averages these four sums.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, Theorem 20.16, p. 414, for $t=\pi/8$. Here the same question
and acceptance rules are used for any real $t$. -/
noncomputable def winProbability (t : ℝ) : ℝ :=
  (∑ x : Fin 2, ∑ y : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
    if (a ≠ b ↔ x = 1 ∧ y = 1) then outcomeMass (if x = 1 then t else 0)
      (if y = 1 then -t else 0) a b else 0) / 4

private theorem win_formula (t : ℝ) :
    winProbability t = (1 + 2 * cos t ^ 2 + sin (2 * t) ^ 2) / 4 := by
  simp [winProbability, Fin.sum_univ_two, outcomeMass_eq, ← two_mul]
  ring

/-- **Exact CHSH success at the draft's two opposite rotation angles.**
With independent fair bit questions, a normalized Bell pair, and computational-basis outputs,
apply $+\pi/8$ on Alice's one-question and $-\pi/8$ on Bob's one-question, otherwise doing
nothing. Accept when the output XOR equals the input AND. The success probability is exactly
$(5+\sqrt 2)/8$, which exceeds $4/5$. This is the value of this strategy, not the quantum value
optimized over all CHSH strategies.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, Theorem 20.16, pp. 414–415. The theorem gives at least $0.8$
for the stated rotations; here the exact average and strict inequality are proved. -/
theorem winProbability_pi_div_eight :
    winProbability (π / 8) = (5 + √2) / 8 ∧ 4 / 5 < winProbability (π / 8) := by
  have h : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : 2 * (π / 8) = π / 4 := by ring
  rw [win_formula, Real.cos_sq, ht, Real.cos_pi_div_four, Real.sin_pi_div_four]
  constructor <;> nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- **Best success probability within the opposite-rotation family.**
Keep the normalized Bell pair, independent uniform question bits, and acceptance when output XOR
equals input AND. If only a one-question triggers a rotation, of $+t$ for Alice and $-t$ for
Bob, every real $t$ gives success at most $13/16$. The choice $t=\pi/6$ attains this value.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §20.3.2, Theorem 20.16, pp. 414–415, proves at least $0.8$ for
$t=\pi/8$. The sharp bound here concerns only variation of this one angle; it is not a bound
on unrestricted entangled strategies. -/
theorem winProbability_optimal_opposite (t : ℝ) :
    winProbability t ≤ 13 / 16 ∧ winProbability (π / 6) = 13 / 16 := by
  have sq (u : ℝ) : winProbability u = (3 + cos (2 * u) - cos (2 * u) ^ 2) / 4 := by
    rw [win_formula, Real.cos_sq]
    nlinarith [sin_sq_add_cos_sq (2 * u)]
  rw [sq, sq, show 2 * (π / 6) = π / 3 by ring, Real.cos_pi_div_three]
  constructor <;> nlinarith [sq_nonneg (cos (2 * t) - 1 / 2)]

end BellOppositeRotations
