/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlternatingPrimeGeometricSum
import Mathlib.Algebra.Ring.GeomSum

/-!
# Alternating geometric sums of prime-power length

The alternating geometric sum of length `p ^ k`, with base `p ^ n`, is a sum of
two integer squares when `p` is prime and congruent to one modulo four.
Splitting a geometric sum into blocks of odd length reduces the result to the
prime-length theorem. The product of two sums of two squares is again such a sum.

The result retains the positive odd exponent and positive power hypotheses of
the existing wanted statement; the induction also includes the power `k = 0`.

The proof uses the prime-length result in Theorem 7 and the block
factorization from the proof of Corollary 8 in Lorenz Halbeisen, Norbert
Hungerbühler and Franz Lemmermeyer, *Geometric Sums as Sums of Two Squares*,
INTEGERS 26 (2026), A30.
<https://math.colgate.edu/~integers/aa30/aa30.pdf>

For length `q = p ^ k`, Corollary 8 uses base `q ^ n = p ^ (k * n)` for
positive odd `n`. Here the base is `p ^ n` with positive odd `n` independent of
`k`.
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

private theorem alternating_sum_eq_geom (p n m : ℕ) :
    (∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) =
      ∑ j ∈ Finset.range m, (-(p : ℤ) ^ n) ^ j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_pow ((p : ℤ) ^ n) j, ← pow_mul]

/-- **Alternating geometric sums with $p^k$ terms, $p \equiv 1 \pmod 4$, as sums of two squares.**
Let $p$ be a prime with $p \equiv 1 \pmod 4$, let $n$ be a positive odd integer, let $k$ be a
positive integer, and put $q = p^k$. Then there are integers $a, b$ with
$\sum_{j=0}^{q-1} (-1)^j p^{nj} = 1 - p^n + p^{2n} - \cdots + p^{(q-1)n} = a^2 + b^2$.

Corollary 8 in Halbeisen, Hungerbühler and Lemmermeyer,
*Geometric Sums as Sums of Two Squares*, p. 15, uses ratio $-q^n=-p^{kn}$.
The sum above uses ratio $-p^n$, with $n$ independent of $k$. It follows by
applying the block factorization in the proof of Corollary 8 and then Theorem 7
(p. 13) to each factor. -/
public theorem altGeomSumPow_eq_sq_add_sq (p n k : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hn : Odd n) (hn0 : 0 < n) (hk : 1 ≤ k) :
    ∃ a b : ℤ,
      (∑ j ∈ Finset.range (p ^ k), (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) =
        a ^ 2 + b ^ 2 := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hk0 : 0 ≤ k := (Nat.zero_le 1).trans hk
  clear hk
  let x : ℤ := -(p : ℤ) ^ n
  have hx : x - 1 ≠ 0 := by
    have hpow : 1 < (p : ℤ) ^ n :=
      one_lt_pow₀ (by exact_mod_cast hp.one_lt) hn0.ne'
    dsimp [x]
    omega
  induction k, hk0 using Nat.le_induction with
  | base => exact ⟨1, 0, by simp⟩
  | succ k _ ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨c, d, hcd⟩ := (altGeomSum_pythagorean_one_mod_four p (n * p ^ k) hp hp4).2
    have hpko : Odd (p ^ k) := hpo.pow
    have hxpow : x ^ (p ^ k) = -(p : ℤ) ^ (n * p ^ k) := by
      calc
        x ^ (p ^ k) = ((-(p : ℤ)) ^ n) ^ (p ^ k) := by rw [hn.neg_pow]
        _ = (-(p : ℤ)) ^ (n * p ^ k) := by rw [pow_mul]
        _ = _ := (hn.mul hpko).neg_pow (p : ℤ)
    have hfactor :
        (∑ j ∈ Finset.range (p ^ (k + 1)), (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) =
          (∑ j ∈ Finset.range (p ^ k), (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) *
            (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ ((n * p ^ k) * j)) := by
      simp only [alternating_sum_eq_geom]
      change (∑ j ∈ Finset.range (p ^ (k + 1)), x ^ j) =
        (∑ j ∈ Finset.range (p ^ k), x ^ j) *
          (∑ j ∈ Finset.range p, (-(p : ℤ) ^ (n * p ^ k)) ^ j)
      rw [← hxpow, pow_succ p k]
      apply mul_right_cancel₀ hx
      rw [geom_sum_mul, mul_right_comm, geom_sum_mul, mul_geom_sum, pow_mul]
    refine ⟨a * (c : ℤ) - b * (d : ℤ), a * (d : ℤ) + b * (c : ℤ), ?_⟩
    rw [hfactor, hab, hcd]
    ring

end MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted
