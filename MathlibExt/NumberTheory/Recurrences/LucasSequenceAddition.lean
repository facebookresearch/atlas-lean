/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Addition and symmetric weighted sums for Lucas sequences

This module proves the addition formulas for integers $P, Q$ with $Q \ne 0$ and natural indices
$m, n$, where $U = U(P,Q)$ and $V = V(P,Q)$ are the Lucas sequences:
$2U_{m+n} = U_m V_n + V_m U_n$ and $2V_{m+n} = V_m V_n + (P^2 - 4Q) U_m U_n$.
Both sides of each formula satisfy the same recurrence in $n$. The case $n = 1$ follows from
$V_m = 2U_{m+1} - P U_m$.

For the same parameters, a symmetric real array $T$ and natural numbers $k, m, n$, we also
prove the weighted sum identity of Kruchinin and Perminova: the addition formula pairs the
terms at $i$ and $n-i$. This specializes the paper's real recurrence parameters to
$a = P$ and $b = -Q$ with $P, Q$ integral and $Q \ne 0$.

## References

- Vladimir V. Kruchinin and Maria Y. Perminova, *Identities and Hadamard Product of the Generalized
  Fibonacci, Lucas, Catalan, and Harmonic Numbers*, Journal of Integer Sequences 28 (2025),
  Article 25.8.8, pp. 1–17, Proposition 1 (pp. 5–6) and Theorem 2 (pp. 6–7).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Perminova/perm3.html
- Dan Kalman and Robert Mena, *The Fibonacci Numbers—Exposed*, Mathematics Magazine 76 (2003),
  pp. 167–181, cited for the addition identity used in deriving Proposition 1 (equation (4)
  in Kruchinin and Perminova).
- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25 (2025),
  Article A107, pp. 1–32, Proposition 2.3 (i) (p. 3) gives the doubling formula for nondegenerate
  sequences. Here the doubling formula uses the addition identity and does not need nondegeneracy.
  https://math.colgate.edu/~integers/z107/z107.pdf
- The proof of `two_mul_lucasV_add` was moved from
  `LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime`.
-/

public section

namespace MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

open MetaMathlibExt

/-- The companion Lucas sequence in terms of the first one: $V_n = 2U_{n+1} - P U_n$. -/
private theorem lucasV_eq_two_mul_lucasU_add_one_sub (params : LucasSequenceParams) (n : ℕ) :
    lucasV params n = 2 * lucasU params (n + 1) - params.p * lucasU params n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU, lucasV]
  | one => simp only [lucasU, lucasV]; ring
  | more n ih0 ih1 =>
    have hV : lucasV params (n + 2) =
        params.p * lucasV params (n + 1) - params.q * lucasV params n := rfl
    rw [hV, lucasU_add_two params (n + 1), ih0, ih1]
    linear_combination params.p * lucasU_add_two params n

/-- **Addition formula $2U_{m+n} = U_m V_n + V_m U_n$ for Lucas sequences.** For all integers
$P$ and $Q$ with $Q \neq 0$ and all natural numbers $m$ and $n$, the Lucas sequences
$U_n = U_n(P, Q)$ and $V_n = V_n(P, Q)$ satisfy $2U_{m+n} = U_m V_n + V_m U_n$.

This is the integer specialization of the paper's Proposition 1: its generalized Fibonacci
numbers $F_n$ and Lucas numbers $L_n$, with recurrence $x_{n+2} = a x_{n+1} + b x_n$, are
$U_n(a, -b)$ and $V_n(a, -b)$, and the paper allows real $a$ and $b$.

Source: Vladimir V. Kruchinin and Maria Y. Perminova,
"Identities and Hadamard Product of the Generalized
Fibonacci, Lucas, Catalan, and Harmonic Numbers",
Proposition 1. -/
theorem two_mul_lucasU_add
    (params : MetaMathlibExt.LucasSequenceParams) (m n : ℕ) :
    2 * MetaMathlibExt.lucasU params (m + n) =
      MetaMathlibExt.lucasU params m * MetaMathlibExt.lucasV params n +
        MetaMathlibExt.lucasV params m * MetaMathlibExt.lucasU params n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [lucasU, lucasV, Nat.add_zero]; ring
  | one =>
    rw [lucasV_eq_two_mul_lucasU_add_one_sub params m]
    simp only [lucasU, lucasV]
    ring
  | more n ih0 ih1 =>
    have hV : lucasV params (n + 2) =
        params.p * lucasV params (n + 1) - params.q * lucasV params n := rfl
    rw [show m + (n + 1) = m + n + 1 by omega] at ih1
    rw [show m + (n + 2) = m + n + 2 by omega, lucasU_add_two params (m + n),
      lucasU_add_two params n, hV]
    linear_combination params.p * ih1 - params.q * ih0

/-- **Addition formula for the companion Lucas sequence.** For all integers $P$ and $Q$ with
$Q \ne 0$ and all natural numbers $m$ and $n$, the Lucas sequences $U_n = U_n(P, Q)$ and
$V_n = V_n(P, Q)$ satisfy $2V_{m+n} = V_m V_n + (P^2 - 4Q) U_m U_n$. -/
theorem _root_.MetaMathlibExt.two_mul_lucasV_add (L : LucasSequenceParams) (m n : ℕ) :
    2 * lucasV L (m + n) =
      lucasV L m * lucasV L n + (L.p ^ 2 - 4 * L.q) * lucasU L m * lucasU L n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [lucasU, lucasV, Nat.add_zero]; ring
  | one =>
    have h0 := lucasV_eq_two_mul_lucasU_add_one_sub L m
    have h1 := lucasV_eq_two_mul_lucasU_add_one_sub L (m + 1)
    have hr := lucasU_add_two L m
    simp only [lucasU, lucasV]
    linear_combination 2 * h1 - L.p * h0 + 4 * hr
  | more n ih0 ih1 =>
    have hVm : lucasV L (m + n + 2) =
        L.p * lucasV L (m + n + 1) - L.q * lucasV L (m + n) := rfl
    have hVn : lucasV L (n + 2) =
        L.p * lucasV L (n + 1) - L.q * lucasV L n := rfl
    rw [show m + (n + 1) = m + n + 1 by omega] at ih1
    rw [show m + (n + 2) = m + n + 2 by omega, hVm, hVn, lucasU_add_two L n]
    linear_combination L.p * ih1 - L.q * ih0

/-- **Theorem 2** (integer specialization): for a symmetric
array `T` (`T_{i, j} = T_{j, i}`) and
`p_n = ∑_{i=0}^n T_{n-i, i}`,
`p_n F_{kn + 2m} = ∑_{i=0}^n T_{n-i, i} L_{ki + m} F_{k(n-i) + m}`
for all `k, m, n ∈ ℕ`.

Source: Vladimir V. Kruchinin and Maria Y. Perminova,
"Identities and Hadamard Product of the Generalized
Fibonacci, Lucas, Catalan, and Harmonic Numbers",
Journal of Integer Sequences 28 (2025), Article 25.8.8, Theorem 2 (`jis-2025-25.8.8-thm-2`). `T` is
real as in
the paper; the paper's hypothesis `T_{i, n-i} = T_{n-i, i}`
for all `i ≤ n` is symmetry of `T`. -/
theorem sum_symm_mul_lucasU_eq_sum_mul_lucasV_mul_lucasU
    (params : MetaMathlibExt.LucasSequenceParams) (T : ℕ → ℕ → ℝ)
    (hT : ∀ i j, T i j = T j i) (k m n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), T (n - i) i) *
        (MetaMathlibExt.lucasU params (k * n + 2 * m) : ℝ) =
      ∑ i ∈ Finset.range (n + 1),
        T (n - i) i * (MetaMathlibExt.lucasV params (k * i + m) : ℝ) *
          (MetaMathlibExt.lucasU params (k * (n - i) + m) : ℝ) := by
  let U (j : ℕ) : ℝ := MetaMathlibExt.lucasU params j
  let V (j : ℕ) : ℝ := MetaMathlibExt.lucasV params j
  let a (i : ℕ) := k * i + m
  let A (i : ℕ) := T (n - i) i * V (a i) * U (a (n - i))
  let B (i : ℕ) := T (n - i) i * U (a i) * V (a (n - i))
  have hreflect : ∑ i ∈ Finset.range (n + 1), B i =
      ∑ i ∈ Finset.range (n + 1), A i := by
    rw [← Finset.sum_range_reflect B (n + 1), Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hback : n - (n - i) = i := by omega
    dsimp [A, B]
    rw [hback, hT i (n - i)]
    ring
  have hadd (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      2 * U (k * n + 2 * m) * T (n - i) i = A i + B i := by
    have hi' := Finset.mem_range.mp hi
    have hindex : a i + a (n - i) = k * n + 2 * m := by
      dsimp [a]
      have hn : i + (n - i) = n := by omega
      calc
        k * i + m + (k * (n - i) + m) = k * (i + (n - i)) + 2 * m := by ring
        _ = k * n + 2 * m := by rw [hn]
    have h : 2 * U (a i + a (n - i)) = U (a i) * V (a (n - i)) + V (a i) * U (a (n - i)) := by
      dsimp [U, V]
      exact_mod_cast two_mul_lucasU_add params (a i) (a (n - i))
    rw [hindex] at h
    dsimp [A, B]
    linear_combination T (n - i) i * h
  have hsum := Finset.sum_congr rfl hadd
  rw [Finset.sum_add_distrib, hreflect, ← Finset.mul_sum] at hsum
  change (∑ i ∈ Finset.range (n + 1), T (n - i) i) * U (k * n + 2 * m) =
    ∑ i ∈ Finset.range (n + 1), A i
  linear_combination hsum / 2

end MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

namespace MetaMathlibExt

/-- **Doubling formula $U_{2n} = U_n V_n$ for Lucas sequences.** Let $P$ and $Q$ be integers with
$Q \ne 0$, and let $U$ and $V$ be the Lucas sequences $U(P, Q)$ and $V(P, Q)$. Then
$U_{2n} = U_n V_n$ for every natural number $n$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Proposition 2.3 (i) (`integers-2025-A107-prop-2-3`). -/
theorem lucasU_two_mul_eq_lucasU_mul_lucasV
    (L : LucasSequenceParams) (n : ℕ) :
    lucasU L (2 * n) = lucasU L n * lucasV L n := by
  have h :=
    MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted.two_mul_lucasU_add
      L n n
  rw [show n + n = 2 * n by omega] at h
  have h2 : 2 * lucasU L (2 * n) = 2 * (lucasU L n * lucasV L n) := by
    linear_combination h
  omega

end MetaMathlibExt
