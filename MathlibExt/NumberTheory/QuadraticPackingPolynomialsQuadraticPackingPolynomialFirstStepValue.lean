/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticPackingPolynomials
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.QuadraticPackingPolynomialsShearedCriterion

/-!
# First step value and sheared form of a quadratic packing polynomial

For positive coprime natural numbers `m, n` and a quadratic packing polynomial on their
lattice sector with positive natural step difference `k`, the established necessary form
and first-height formula give the value at the first step of the `k`-th staircase and
the horizontal linear coefficient of the sheared polynomial.

## Main results

- `MetaMathlibExt.quadraticPackingPolynomial_first_step_value` proves both identities.

## References

Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on
Sectors of R^2*, INTEGERS 25 (2025), Article A81.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **First step value and sheared form of a quadratic packing polynomial.** Let $m, n$ be
coprime positive integers, let $l = \gcd(m - 1, n)$, and let $P$ be a quadratic packing
polynomial on the lattice points $I(n/m)$ of the sector of slope $n/m$ whose step difference
for $m, n$ is a positive integer $k$. Put $F = P(0, 0)$ and
$\hat P(x, y) = P(x + \frac{m - 1}{n} y, y)$, and let $\bar y_k$ be the height of the first step
of the $k$-th staircase of the sector. Then $\hat P(k/(n/l), \bar y_k) = F + k$, and for all
real $x, y$ one has $\hat P(x, y) = \frac{n}{2} x (x - 1) + D x + \frac{k}{n/l} y + F$ with
$D = n/l - (kl - n)/2 - \bar y_k$.

The step difference is taken as a natural number; by Theorem 1 of the source it is an integer
for every quadratic packing polynomial.

Source: Brandt and Gjaldbæk, *Classification of Quadratic Packing Polynomials on Sectors of
R^2*, INTEGERS 25 (2025), Article A81, Lemma 1 (`integers-2025-A81-lem-1`). -/
public theorem quadraticPackingPolynomial_first_step_value {m n k : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hmn : Nat.Coprime m n) {P : ℝ → ℝ → ℝ}
    (hP : IsQuadraticPackingPolynomial (sectorLatticePoints ((n : ℝ) / m)) P)
    (hk : 0 < k) (hkP : consecutiveStepDifference m n P = k) :
    let l : ℝ := Nat.gcd (m - 1) n
    let Phat : ℝ → ℝ → ℝ := fun x y => P (x + ((m : ℝ) - 1) / n * y) y
    Phat (k / (n / l)) (staircaseFirstHeight m n k) = P 0 0 + k ∧
      ∀ x y, Phat x y = (n : ℝ) / 2 * x * (x - 1) +
        (n / l - (k * l - n) / 2 - staircaseFirstHeight m n k) * x + k / (n / l) * y + P 0 0
    := by
  have hl : 0 < Nat.gcd (m - 1) n := Nat.gcd_pos_of_pos_right _ hn
  have hd : 0 < n / Nat.gcd (m - 1) n :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)) hl
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlR : (Nat.gcd (m - 1) n : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hheight : (staircaseFirstHeight m n k : ℝ) =
      (n : ℝ) / Nat.gcd (m - 1) n - 1 := by
    rw [quadraticPackingPolynomial_staircaseFirstHeight hm hn hmn hP hk hkP,
      Nat.cast_sub hd, Nat.cast_one, Nat.cast_div (Nat.gcd_dvd_right _ _) hlR]
  obtain ⟨_, _, hform⟩ := quadraticPackingPolynomial_necessary_form hm hn hmn hP hk hkP
  dsimp only
  constructor
  · rw [hform, hheight]
    field_simp [hnR, hlR]
    ring
  · intro x y
    rw [hform, hheight]
    field_simp [hnR, hlR]
    ring

end

end MetaMathlibExt
