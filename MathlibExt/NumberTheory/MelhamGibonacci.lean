/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Melham-type identities for gibonacci sequences

For sequences on the integers satisfying the Fibonacci recurrence at every index, the
sum of squares in an even window reduces to its two central entries. Polarization gives
the corresponding sum of products for two real sequences with arbitrary integer shifts.
Applying this formula to the three pairings of four sequences gives the four-sequence identity.

## References

* R. S. Melham, *Ye olde Fibonacci curiosity shoppe revisited*, Fibonacci Quarterly 42 (2004),
  pp. 155–160, Theorem 1.
* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences
  27 (2024), Article 24.6.2, pp. 1–57, Proposition 8 and equation (58) on p. 19, and
  Propositions 33 and 34 on p. 40,
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf.
-/

namespace MetaMathlibExt

@[expose] public section

/-- Closed form for a gibonacci sequence at naturals-shifted indices. -/
private theorem gib_shift {R : Type*} [CommRing R] (G : ℤ → R)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (i : ℤ) (m : ℕ) :
    G (i + (m : ℤ) + 1) =
      (Nat.fib (m + 1) : R) * G (i + 1) +
        (Nat.fib m : R) * G i := by
  have both : ∀ t : ℕ, G (i + (t : ℤ) + 1) =
          (Nat.fib (t + 1) : R) * G (i + 1) +
            (Nat.fib t : R) * G i ∧
        G (i + ((t + 1 : ℕ) : ℤ) + 1) =
          (Nat.fib (t + 1 + 1) : R) * G (i + 1) +
            (Nat.fib (t + 1) : R) * G i := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Nat.fib_one, Nat.fib_zero]
      · have h := hG i
        have eL : i + (((0 + 1 : ℕ)) : ℤ) + 1 = i + 2 := by push_cast; ring
        have e1 : (0 + 1 + 1 : ℕ) = 2 := by ring
        have e2 : (0 + 1 : ℕ) = 1 := by ring
        rw [eL, e1, e2, Nat.fib_two, Nat.fib_one, Nat.cast_one, one_mul, one_mul]
        exact h
    | succ n ih =>
      obtain ⟨hPn, hPn1⟩ := ih
      refine ⟨hPn1, ?_⟩
      have hrec := hG (i + (n : ℤ) + 1)
      have eL : (i + (n : ℤ) + 1) + 2 = i + (((n + 1 + 1 : ℕ)) : ℤ) + 1 := by
        push_cast; ring
      have eM : (i + (n : ℤ) + 1) + 1 = i + (((n + 1 : ℕ)) : ℤ) + 1 := by
        push_cast; ring
      rw [eL, eM] at hrec
      rw [hPn1, hPn] at hrec
      have fA0 := Nat.fib_add_two (n := n + 1)
      have en : n + 1 + 2 = n + 1 + 1 + 1 := by ring
      rw [en] at fA0
      have fB0 := Nat.fib_add_two (n := n)
      have en2 : n + 2 = n + 1 + 1 := by ring
      rw [en2] at fB0
      have fAz : (Nat.fib (n + 1 + 1 + 1) : R) =
          (Nat.fib (n + 1) : R) + (Nat.fib (n + 1 + 1) : R) := by
        simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) fA0
      have fBz : (Nat.fib (n + 1 + 1) : R) =
          (Nat.fib n : R) + (Nat.fib (n + 1) : R) := by
        simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) fB0
      rw [hrec]
      linear_combination -(G (i + 1)) * fAz - (G i) * fBz
  exact (both m).1

/-- Sum of squares of `2 * n` consecutive gibonacci values. -/
private theorem gib_sum_sq {R : Type*} [CommRing R] (G : ℤ → R)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (k : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), (G (k + j)) ^ 2 =
      (Nat.fib (2 * n) : R) *
        ((G (k + (n : ℤ) - 1)) ^ 2 + (G (k + (n : ℤ))) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : G (k + (n : ℤ) + 1) = G (k + (n : ℤ)) + G (k + (n : ℤ) - 1) := by
      have h := hG (k + (n : ℤ) - 1)
      have e1 : (k + (n : ℤ) - 1) + 2 = k + (n : ℤ) + 1 := by ring
      have e2 : (k + (n : ℤ) - 1) + 1 = k + (n : ℤ) := by ring
      rw [e1, e2] at h
      exact h
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have s1 := gib_shift G hG (k + (n : ℤ) - 1) n
    have q1 : (k + (n : ℤ) - 1) + (n : ℤ) + 1 = k + (((2 * n : ℕ)) : ℤ) := by
      push_cast; ring
    have q2 : (k + (n : ℤ) - 1) + 1 = k + (n : ℤ) := by ring
    rw [q1, q2] at s1
    have s2 := gib_shift G hG (k + (n : ℤ) - 1) (n + 1)
    have q3 : (k + (n : ℤ) - 1) + (((n + 1 : ℕ)) : ℤ) + 1 =
        k + (((2 * n + 1 : ℕ)) : ℤ) := by push_cast; ring
    rw [q3, q2] at s2
    rw [s1, s2]
    have kr1 : k + (((n + 1 : ℕ)) : ℤ) - 1 = k + (n : ℤ) := by push_cast; ring
    have kr2 : k + (((n + 1 : ℕ)) : ℤ) = k + (n : ℤ) + 1 := by push_cast; ring
    have kF : 2 * n + 1 + 1 = 2 * n + 2 := by ring
    rw [kr1, kr2, kF, hc]
    have d10 := Nat.fib_add n n
    have ed1 : n + n + 1 = 2 * n + 1 := by ring
    rw [ed1] at d10
    have d1 : (Nat.fib (2 * n + 1) : R) =
        (Nat.fib n : R) * (Nat.fib n : R) +
          (Nat.fib (n + 1) : R) * (Nat.fib (n + 1) : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) d10
    have d20 := Nat.fib_add (n + 1) n
    have ed2 : (n + 1) + n + 1 = 2 * n + 2 := by ring
    rw [ed2] at d20
    have d2 : (Nat.fib (2 * n + 2) : R) =
        (Nat.fib (n + 1) : R) * (Nat.fib n : R) +
          (Nat.fib (n + 1 + 1) : R) * (Nat.fib (n + 1) : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) d20
    have d30 := Nat.fib_add (n + 1) (n + 1)
    have ed3 : (n + 1) + (n + 1) + 1 = 2 * n + 3 := by ring
    rw [ed3] at d30
    have d3 : (Nat.fib (2 * n + 3) : R) =
        (Nat.fib (n + 1) : R) * (Nat.fib (n + 1) : R) +
          (Nat.fib (n + 1 + 1) : R) *
            (Nat.fib (n + 1 + 1) : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) d30
    have r10 := Nat.fib_add_two (n := 2 * n)
    have r1 : (Nat.fib (2 * n) : R) + (Nat.fib (2 * n + 1) : R) =
        (Nat.fib (2 * n + 2) : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) r10.symm
    have r20 := Nat.fib_add_two (n := 2 * n + 1)
    have ea : (2 * n + 1) + 2 = 2 * n + 3 := by ring
    have eb : (2 * n + 1) + 1 = 2 * n + 2 := by ring
    rw [ea, eb] at r20
    have r2 : (Nat.fib (2 * n + 3) : R) =
        (Nat.fib (2 * n + 1) : R) +
        (Nat.fib (2 * n + 2) : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun m : ℕ => (m : R)) r20
    linear_combination (G (k + (n : ℤ) - 1)) ^ 2 * r1 -
      (G (k + (n : ℤ) - 1)) ^ 2 * d1 -
      2 * (G (k + (n : ℤ) - 1)) * (G (k + (n : ℤ))) * d2 +
      (G (k + (n : ℤ))) ^ 2 * r1 + (G (k + (n : ℤ))) ^ 2 * r2 -
      (G (k + (n : ℤ))) ^ 2 * d3

-- The entries just outside the middle pair are its difference and sum.
private theorem gib_centered_neighbors {R : Type*} [Ring R] (G : ℤ → R)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (u : ℤ) :
    G (u - 2) = G u - G (u - 1) ∧ G (u + 1) = G u + G (u - 1) := by
  have h := hG (u - 2)
  rw [show u - 2 + 2 = u by omega, show u - 2 + 1 = u - 1 by omega] at h
  refine ⟨eq_sub_of_add_eq ?_, ?_⟩
  · rw [add_comm, ← h]
  · simpa only [show u - 1 + 2 = u + 1 by omega, show u - 1 + 1 = u by omega] using hG (u - 1)

/-- **Melham's gibonacci sum-of-squares identity, general form.** Let
$G : \mathbb{Z} \to \mathbb{Z}$ satisfy $G(j+2) = G(j+1) + G(j)$ for every integer $j$, and let
$F_m$ denote the $m$-th Fibonacci number. Then for every integer $k$ and every natural number $n$,
$$6\Bigl(\sum_{j=0}^{2n-1} G(k+j)^2\Bigr)^2 =
F_{2n}^2\bigl(G(k+n-2)^4 + 4G(k+n-1)^4 + 4G(k+n)^4 + G(k+n+1)^4\bigr).$$

The source states this identity with the additional hypotheses that $G(0) \ne 0$ or $G(1) \ne 0$
and that $n \ge 1$. -/
theorem melham_fibonacci_gibonacci_sum_of_squares_general
    (G : ℤ → ℤ)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (k : ℤ) (n : ℕ) :
    6 * (∑ j ∈ Finset.range (2 * n), (G (k + j)) ^ 2) ^ 2 =
      (Nat.fib (2 * n) : ℤ) ^ 2 *
        ((G (k + n - 2)) ^ 4 + 4 * (G (k + n - 1)) ^ 4 +
          4 * (G (k + n)) ^ 4 + (G (k + n + 1)) ^ 4) := by
  have key := gib_sum_sq G hG k n
  obtain ⟨w_eq, hz⟩ := gib_centered_neighbors G hG (k + n)
  have quart : (G (k + (n : ℤ) - 2)) ^ 4 + 4 * (G (k + (n : ℤ) - 1)) ^ 4 +
      4 * (G (k + (n : ℤ))) ^ 4 + (G (k + (n : ℤ) + 1)) ^ 4 =
      6 * ((G (k + (n : ℤ) - 1)) ^ 2 + (G (k + (n : ℤ))) ^ 2) ^ 2 := by
    rw [w_eq, hz]; ring
  rw [key, quart]
  ring

set_option linter.unusedVariables false in
/-- **Melham's gibonacci sum-of-squares identity.** Let $G : \mathbb{Z} \to \mathbb{Z}$ satisfy
$G(j+2) = G(j+1) + G(j)$ for every integer $j$, with $G(0) \ne 0$ or $G(1) \ne 0$, and let $F_m$
denote the $m$-th Fibonacci number. Then for every integer $k$ and every natural number $n \ge 1$,
$$6\Bigl(\sum_{j=0}^{2n-1} G(k+j)^2\Bigr)^2 =
F_{2n}^2\bigl(G(k+n-2)^4 + 4G(k+n-1)^4 + 4G(k+n)^4 + G(k+n+1)^4\bigr).$$

The hypotheses $G(0) \ne 0$ or $G(1) \ne 0$ and $n \ge 1$ are not needed; they keep the shape of
the source.

Proves `Wanted` entry `melham_fibonacci_gibonacci_sum_of_squares`.

Source: concept `jis_dep_be96b0afb535ec80f792ab13`.

Source: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.tex>,
lines 92–103, 877–880, and 1824–1828.
Source hash `ebe2bfa5fe4599897b5f3944fbec475e37d8ef74af7d901116b07e8b81ba229b`.
-/
theorem melham_fibonacci_gibonacci_sum_of_squares
    (G : ℤ → ℤ)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hG_nonzero : G 0 ≠ 0 ∨ G 1 ≠ 0)
    (k : ℤ) (n : ℕ) (hn : 0 < n) :
    6 * (∑ j ∈ Finset.range (2 * n), (G (k + j)) ^ 2) ^ 2 =
      (Nat.fib (2 * n) : ℤ) ^ 2 *
        ((G (k + n - 2)) ^ 4 + 4 * (G (k + n - 1)) ^ 4 +
          4 * (G (k + n)) ^ 4 + (G (k + n + 1)) ^ 4) :=
  melham_fibonacci_gibonacci_sum_of_squares_general G hG k n

-- Polarize the square-sum formula on the sum of the two shifted sequences.
private theorem gib_sum_mul (A B : ℤ → ℝ)
    (hA : ∀ j : ℤ, A (j + 2) = A (j + 1) + A j)
    (hB : ∀ j : ℤ, B (j + 2) = B (j + 1) + B j) (a b : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), A (a + j) * B (b + j) =
      (Nat.fib (2 * n) : ℝ) *
        (A (a + n - 1) * B (b + n - 1) + A (a + n) * B (b + n)) := by
  have hsum (j : ℤ) : A (a + (j + 2)) + B (b + (j + 2)) =
      A (a + (j + 1)) + B (b + (j + 1)) + (A (a + j) + B (b + j)) := by
    simp only [← add_assoc a, ← add_assoc b, hA, hB]
    ring
  have hab := gib_sum_sq (fun j => A (a + j) + B (b + j)) hsum 0 n
  simp only [zero_add, ← add_sub_assoc] at hab
  have expand :
      (∑ j ∈ Finset.range (2 * n), (A (a + j) + B (b + j)) ^ 2) =
        (∑ j ∈ Finset.range (2 * n), (A (a + j)) ^ 2) +
          (∑ j ∈ Finset.range (2 * n), (B (b + j)) ^ 2) +
          2 * (∑ j ∈ Finset.range (2 * n), A (a + j) * B (b + j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [expand, gib_sum_sq A hA a n, gib_sum_sq B hB b n] at hab
  linear_combination (1 / 2 : ℝ) * hab

/-- **Four-sequence Melham-type identity for gibonacci sequences.** Let
$G, H, I, J : \mathbb{Z} \to \mathbb{R}$ satisfy $G_{j+2} = G_{j+1} + G_j$ for every integer $j$,
and likewise $H$, $I$ and $J$, and let $F_m$ denote the Fibonacci numbers. For every natural
number $n$ and all integers $k$, $r$, $s$ and $t$, writing
$S(X, x; Y, y) = \sum_{j=0}^{2n-1} X_{x+j} Y_{y+j}$ for sequences $X, Y$ and integers $x, y$,
$$
2 S(G, k; J, t) S(H, r; I, s) + 2 S(I, s; J, t) S(G, k; H, r) +
2 S(G, k; I, s) S(H, r; J, t)
= F_{2n}^2 \big(G_{k+n-2} H_{r+n-2} I_{s+n-2} J_{t+n-2} +
4 G_{k+n-1} H_{r+n-1} I_{s+n-1} J_{t+n-1} + 4 G_{k+n} H_{r+n} I_{s+n} J_{t+n} +
G_{k+n+1} H_{r+n+1} I_{s+n+1} J_{t+n+1}\big).
$$

The source leaves $n$ unquantified; it is taken to be a natural number.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 34
(`jis-2024-24.6.2-prop-34`). -/
theorem four_gibonacci_melham_type_identity
    (G H I J : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j)
    (hJ : ∀ j : ℤ, J (j + 2) = J (j + 1) + J j) (n : ℕ) (k r s t : ℤ) :
    2 * (∑ j ∈ Finset.range (2 * n), G (k + j) * J (t + j)) *
          (∑ j ∈ Finset.range (2 * n), H (r + j) * I (s + j)) +
        2 * (∑ j ∈ Finset.range (2 * n), I (s + j) * J (t + j)) *
          (∑ j ∈ Finset.range (2 * n), G (k + j) * H (r + j)) +
        2 * (∑ j ∈ Finset.range (2 * n), G (k + j) * I (s + j)) *
          (∑ j ∈ Finset.range (2 * n), H (r + j) * J (t + j)) =
      (Nat.fib (2 * n) : ℝ) ^ 2 *
        (G (k + n - 2) * H (r + n - 2) * I (s + n - 2) * J (t + n - 2) +
          4 * G (k + n - 1) * H (r + n - 1) * I (s + n - 1) * J (t + n - 1) +
          4 * G (k + n) * H (r + n) * I (s + n) * J (t + n) +
          G (k + n + 1) * H (r + n + 1) * I (s + n + 1) * J (t + n + 1)) := by
  rw [gib_sum_mul G J hG hJ, gib_sum_mul H I hH hI, gib_sum_mul I J hI hJ,
    gib_sum_mul G H hG hH, gib_sum_mul G I hG hI, gib_sum_mul H J hH hJ]
  obtain ⟨gm, gp⟩ := gib_centered_neighbors G hG (k + n)
  obtain ⟨hm, hp⟩ := gib_centered_neighbors H hH (r + n)
  obtain ⟨im, ip⟩ := gib_centered_neighbors I hI (s + n)
  obtain ⟨jm, jp⟩ := gib_centered_neighbors J hJ (t + n)
  rw [gm, gp, hm, hp, im, ip, jm, jp]
  ring

/-- **Companion of Melham's sum-of-squares identity for gibonacci sequences.** Let
$G : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$, satisfy $G_{j+2} = G_{j+1} + G_j$ for
every integer $j$, and let $F_m$ be the Fibonacci numbers. Then for every natural number $n$ and
every integer $k$ (the sums below are empty when $n = 0$),
$$
6 \Bigl(\sum_{j=0}^{2n-1} G_{j+k}^2\Bigr)
\Bigl(\sum_{j=0}^{2n-1} G_{j+k} (G_{j+k+1} + G_{j+k-1})\Bigr) =
F_{2n}^2 \bigl(G_{k+n-2}^3 (G_{k+n-1} + G_{k+n-3}) + 4 G_{k+n-1}^3 (G_{k+n} + G_{k+n-2}) +
4 G_{k+n}^3 (G_{k+n+1} + G_{k+n-1}) + G_{k+n+1}^3 (G_{k+n+2} + G_{k+n})\bigr).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 8
(`jis-2024-24.6.2-prop-8`). -/
theorem gibonacci_sum_sq_mul_sum_lucas_like
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (n : ℕ) (k : ℤ) :
    6 * (∑ j ∈ Finset.range (2 * n), G (j + k) ^ 2) *
        (∑ j ∈ Finset.range (2 * n), G (j + k) * (G (j + k + 1) + G (j + k - 1))) =
      (Nat.fib (2 * n) : ℝ) ^ 2 *
        (G (k + n - 2) ^ 3 * (G (k + n - 1) + G (k + n - 3)) +
          4 * G (k + n - 1) ^ 3 * (G (k + n) + G (k + n - 2)) +
          4 * G (k + n) ^ 3 * (G (k + n + 1) + G (k + n - 1)) +
          G (k + n + 1) ^ 3 * (G (k + n + 2) + G (k + n))) := by
  let J (j : ℤ) := G (j + 1) + G (j - 1)
  have hJ (j : ℤ) : J (j + 2) = J (j + 1) + J j := by
    have hp := hG (j + 1)
    have hm := hG (j - 1)
    rw [show j + 1 + 2 = j + 2 + 1 by omega] at hp
    rw [show j - 1 + 2 = j + 2 - 1 by omega, show j - 1 + 1 = j + 1 - 1 by omega] at hm
    dsimp only [J]
    rw [hp, hm]
    ring
  have h := four_gibonacci_melham_type_identity G G G J hG hG hG hJ n k k k k
  have hsq : (∑ j ∈ Finset.range (2 * n), G (k + j) * G (k + j)) =
      ∑ j ∈ Finset.range (2 * n), G (j + k) ^ 2 := by
    simp only [pow_two, add_comm k]
  have hmix : (∑ j ∈ Finset.range (2 * n), G (k + j) * J (k + j)) =
      ∑ j ∈ Finset.range (2 * n), G (j + k) * (G (j + k + 1) + G (j + k - 1)) := by
    simp only [J, add_comm k]
  rw [hsq, hmix] at h
  simp only [J, show k + (n : ℤ) - 2 + 1 = k + n - 1 by omega,
    show k + (n : ℤ) - 2 - 1 = k + n - 3 by omega,
    show k + (n : ℤ) - 1 + 1 = k + n by omega,
    show k + (n : ℤ) - 1 - 1 = k + n - 2 by omega,
    show k + (n : ℤ) + 1 + 1 = k + n + 2 by omega,
    show k + (n : ℤ) + 1 - 1 = k + n by omega] at h
  linear_combination h

/-- **Mixed Melham-type sum for two gibonacci sequences.** Let $F_m$ be the Fibonacci numbers
($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$), and let $G, H \colon \mathbb{Z} \to \mathbb{R}$
satisfy $G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for
every natural number $n$ and all integers $k$, $r$,
$$6 \Bigl(\sum_{j=0}^{2n-1} G_{k+j}^2\Bigr) \Bigl(\sum_{j=0}^{2n-1} H_{r+j} G_{k+j}\Bigr)
= F_{2n}^2 \bigl(H_{r+n-2} G_{k+n-2}^3 + 4 H_{r+n-1} G_{k+n-1}^3 +
4 H_{r+n} G_{k+n}^3 + H_{r+n+1} G_{k+n+1}^3\bigr).$$

The paper leaves $n$ unquantified; it is taken as a natural number, as in
Proposition 8.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 33
(`jis-2024-24.6.2-prop-33`). -/
theorem six_mul_sum_gibonacci_sq_mul_sum_mixed
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (n : ℕ) (k r : ℤ) :
    6 * (∑ j ∈ Finset.range (2 * n), G (k + j) ^ 2) *
        (∑ j ∈ Finset.range (2 * n), H (r + j) * G (k + j)) =
      (Nat.fib (2 * n) : ℝ) ^ 2 *
        (H (r + n - 2) * G (k + n - 2) ^ 3 + 4 * H (r + n - 1) * G (k + n - 1) ^ 3 +
          4 * H (r + n) * G (k + n) ^ 3 + H (r + n + 1) * G (k + n + 1) ^ 3) := by
  have h := four_gibonacci_melham_type_identity G H G G hG hH hG hG n k r k k
  simp only [pow_two, mul_comm (H _)] at h ⊢
  linear_combination h

end

end MetaMathlibExt
