/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-!
# The Alzer–Richards binomial sum as a hypergeometric series

Pairing consecutive factors in a falling factorial gives the two upper Pochhammer
factors in the terminating hypergeometric expressions for the Alzer–Richards sum.
At the negative integer shift, the ${}_2F_1$ formula follows by reindexing the finite
sum, without taking a limit.

For the shifted specialization with nonvanishing binomial denominators, the
summands telescope after rewriting their factorials. At the integer exceptional
argument, only the last summand survives.

## References

* Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
  Various Related Results*, INTEGERS 25 (2025), Article A61, pp. 1–20, Theorem 9(i)–(ii),
  Equations (15)–(16) (p. 7), and Corollary 2(iii), Equation (21) (p. 8; proof pp. 18–19).
* A. P. Prudnikov, Yu. A. Brychkov, and O. I. Marichev, *Integrals and Series*, vol. 1:
  Elementary Functions, Gordon and Breach Science Publishers, New York, 1986,
  (7.4.4.88), the Pfaff–Saalschütz summation used in the paper's proof of Corollary 2(iii).
  Here a finite telescope replaces that summation.
* A. P. Prudnikov, Yu. A. Brychkov, and O. I. Marichev, *Integrals and Series*, p. 438,
  as cited by Alzer and Richards for the limit relation in their proof of Theorem 9(ii).
  The finite-sum proof here does not use that relation.
-/

namespace MetaMathlibExt

open Finset Polynomial

namespace sum_choose_mul_choose_div_choose_eq_hypergeometric3F2

private lemma choose_eq_rising_div (z : ℂ) (k : ℕ) :
    Ring.choose z k = (ascPochhammer ℂ k).eval (z - k + 1) / k.factorial := by
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval, smul_eq_mul, div_eq_inv_mul]

-- Each pair of factors in the falling factorial contributes one factor at each half-argument.
private lemma paired_factors (z : ℂ) (k : ℕ) :
    (descPochhammer ℂ (2 * k)).eval z = 2 ^ (2 * k) *
      ((ascPochhammer ℂ k).eval (-z / 2) * (ascPochhammer ℂ k).eval ((1 - z) / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, descPochhammer_succ_eval,
      descPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      pow_succ, pow_succ]
    push_cast
    ring

private lemma half_product {m k : ℕ} (hk : 2 * k ≤ m) :
    (ascPochhammer ℂ k).eval (-(m : ℂ) / 2) * (ascPochhammer ℂ k).eval ((1 - (m : ℂ)) / 2) =
      (m.factorial : ℂ) / (2 ^ (2 * k) * (m - 2 * k).factorial) := by
  have hf : ((m - 2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) hf)).2
  calc
    _ = ((m - 2 * k).factorial : ℂ) * (descPochhammer ℂ (2 * k)).eval (m : ℂ) := by
      rw [paired_factors]
      ring
    _ = _ := by
      rw [descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hk]

private lemma rising_ne_zero {z : ℂ} {k N : ℕ} (hk : k ≤ N)
    (hz : ∀ j : ℕ, 1 ≤ j → j ≤ N → z ≠ -j) : (ascPochhammer ℂ k).eval (z + 1) ≠ 0 := by
  intro h
  obtain ⟨i, hi, he⟩ := (ascPochhammer_eval_eq_zero_iff _ _).mp h
  apply hz (i + 1) (by omega) (by omega)
  push_cast
  linear_combination he

end sum_choose_mul_choose_div_choose_eq_hypergeometric3F2

open sum_choose_mul_choose_div_choose_eq_hypergeometric3F2 in
/-- **The Alzer–Richards binomial sum as a ${}_3F_2$ series.** Let $m \ge 1$ be an integer and
let $p, x$ be complex numbers with $p \ne -j$ and $x \ne -j$ for every integer $j$ with
$1 \le j \le \lfloor m/2 \rfloor$. Write $\binom{z}{k} = z(z-1)\cdots(z-k+1)/k!$ for complex $z$
and $(z)_n = z(z+1)\cdots(z+n-1)$ for the rising factorial. Then
$$
\sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m-k}{k} \binom{m+x}{m-k}}{2^{2k} \binom{k+p}{k}} =
\frac{(x+1)_m}{m!} \sum_{n=0}^{\lfloor m/2 \rfloor}
\frac{(-m/2)_n \, ((1-m)/2)_n}{(p+1)_n \, (x+1)_n}.
$$

The sum on the right is the terminating hypergeometric series
${}_3F_2(-m/2, (1-m)/2, 1; p+1, x+1; 1)$, written out up to $n = \lfloor m/2 \rfloor$, beyond
which its terms vanish.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Theorem 9 (i), Equation (15). -/
public theorem sum_choose_mul_choose_div_choose_eq_hypergeometric3F2 {m : ℕ} (hm : 1 ≤ m)
    {p x : ℂ} (hp : ∀ j : ℕ, 1 ≤ j → j ≤ m / 2 → p ≠ -j)
    (hx : ∀ j : ℕ, 1 ≤ j → j ≤ m / 2 → x ≠ -j) :
    ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
        (2 ^ (2 * k) * Ring.choose ((k : ℂ) + p) k) =
      (ascPochhammer ℂ m).eval (x + 1) / (m.factorial : ℂ) *
        ∑ n ∈ range (m / 2 + 1), (ascPochhammer ℂ n).eval (-(m : ℂ) / 2) *
          (ascPochhammer ℂ n).eval ((1 - (m : ℂ)) / 2) /
            ((ascPochhammer ℂ n).eval (p + 1) * (ascPochhammer ℂ n).eval (x + 1)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hmem
  have hk : k ≤ m / 2 := Nat.le_of_lt_succ (mem_range.mp hmem)
  have hkm : k ≤ m := (hk.trans_lt (Nat.div_lt_self hm (by decide))).le
  have hsplit := congrArg (eval (x + 1)) (ascPochhammer_mul ℂ k (m - k))
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast, Nat.add_sub_of_le hkm] at hsplit
  rw [Nat.cast_choose ℂ (show k ≤ m - k by omega), choose_eq_rising_div, choose_eq_rising_div,
    Nat.cast_sub hkm, show (m : ℂ) + x - (m - k) + 1 = x + 1 + k by ring,
    show (k : ℂ) + p - k + 1 = p + 1 by ring, ← hsplit, half_product (by omega : 2 * k ≤ m),
    show m - k - k = m - 2 * k by omega]
  have hf (r : ℕ) : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp [hf, rising_ne_zero hk hp, rising_ne_zero hk hx]

section

open sum_choose_mul_choose_div_choose_eq_hypergeometric3F2

/-- **A binomial sum as a terminating ${}_2F_1$ series.** Write
$x^{\overline{n}} = x(x+1)\cdots(x+n-1)$ for the rising factorial of a complex number $x$, and
$\binom{w}{k} = w(w-1)\cdots(w-k+1)/k!$ for a complex number $w$ and a natural number $k$. Let
$m$ and $\nu$ be natural numbers with $1 \le \nu \le \lfloor m/2 \rfloor$, and let $p$ be a
complex number with $p \ne -j$ for every natural number $j$ with $1 \le j \le \lfloor m/2 \rfloor$.
Then
$$
\sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m-k}{k} \binom{m-\nu}{m-k}}{2^{2k} \binom{k+p}{k}} =
\frac{(m-\nu)!}{2^{2\nu} \, m!} \cdot \frac{(-m)^{\overline{2\nu}}}{(p+1)^{\overline{\nu}}}
\sum_{n=0}^{\lfloor m/2 \rfloor - \nu}
\frac{(\nu - m/2)^{\overline{n}} \, (\nu - (m-1)/2)^{\overline{n}}}
{(\nu + p + 1)^{\overline{n}} \, n!}.
$$

The last sum is the terminating hypergeometric series
${}_2F_1(\nu - m/2, \nu - (m-1)/2; \nu + p + 1; 1)$, whose terms vanish beyond
$n = \lfloor m/2 \rfloor - \nu$.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Theorem 9 (ii), Equation (16). -/
public theorem sum_choose_mul_choose_div_choose_eq_hypergeometric2F1 {m ν : ℕ} (hν : 1 ≤ ν)
    (hνm : ν ≤ m / 2) {p : ℂ} (hp : ∀ j : ℕ, 1 ≤ j → j ≤ m / 2 → p ≠ -j) :
    ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * ((m - ν).choose (m - k) : ℂ) /
        (2 ^ (2 * k) * Ring.choose ((k : ℂ) + p) k) =
      ((m - ν).factorial : ℂ) / (2 ^ (2 * ν) * (m.factorial : ℂ)) *
        ((ascPochhammer ℂ (2 * ν)).eval (-(m : ℂ)) / (ascPochhammer ℂ ν).eval (p + 1)) *
        ∑ n ∈ range (m / 2 - ν + 1), (ascPochhammer ℂ n).eval ((ν : ℂ) - m / 2) *
          (ascPochhammer ℂ n).eval ((ν : ℂ) - ((m : ℂ) - 1) / 2) /
            ((ascPochhammer ℂ n).eval ((ν : ℂ) + p + 1) * (n.factorial : ℂ)) := by
  -- The lower terms vanish, so the remaining index starts at `ν`.
  have hzero : ∑ k ∈ range ν, ((m - k).choose k : ℂ) * ((m - ν).choose (m - k) : ℂ) /
      (2 ^ (2 * k) * Ring.choose ((k : ℂ) + p) k) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hk; omega : m - ν < m - k)]
    simp
  rw [show m / 2 + 1 = ν + (m / 2 - ν + 1) by omega, sum_range_add, hzero, zero_add, mul_sum]
  have hf (r : ℕ) : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hν₂ : 2 * ν ≤ m := by omega
  have hbase : (ascPochhammer ℂ (2 * ν)).eval (-(m : ℂ)) =
      (m.factorial : ℂ) / (m - 2 * ν).factorial := by
    have hsign : (-1 : ℂ) ^ (2 * ν) = 1 := by rw [pow_mul]; norm_num
    apply (eq_div_iff (hf _)).2
    rw [ascPochhammer_eval_neg_eq_descPochhammer, hsign, one_mul,
      descPochhammer_eval_eq_descFactorial, mul_comm, ← Nat.cast_mul,
      Nat.factorial_mul_descFactorial hν₂]
  apply sum_congr rfl
  intro n hn
  have hk : ν + n ≤ m / 2 := by have := mem_range.mp hn; omega
  -- Split the denominator at `ν` and pair the factors of the remaining falling factorial.
  have hsplit := congrArg (eval (p + 1)) (ascPochhammer_mul ℂ ν n)
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at hsplit
  rw [show p + 1 + (ν : ℂ) = (ν : ℂ) + p + 1 by ring] at hsplit
  have hpair := half_product (by omega : 2 * n ≤ m - 2 * ν)
  rw [Nat.cast_sub hν₂] at hpair
  push_cast at hpair
  rw [show -((m : ℂ) - 2 * ν) / 2 = (ν : ℂ) - m / 2 by ring,
    show (1 - ((m : ℂ) - 2 * ν)) / 2 = (ν : ℂ) - ((m : ℂ) - 1) / 2 by ring] at hpair
  rw [Nat.cast_choose ℂ (show ν + n ≤ m - (ν + n) by omega),
    Nat.cast_choose ℂ (show m - (ν + n) ≤ m - ν by omega), choose_eq_rising_div,
    show ((ν + n : ℕ) : ℂ) + p - (ν + n : ℕ) + 1 = p + 1 by ring,
    show m - (ν + n) - (ν + n) = m - 2 * ν - 2 * n by omega,
    show m - ν - (m - (ν + n)) = n by omega,
    show 2 * (ν + n) = 2 * ν + 2 * n by omega, pow_add, ← hsplit, hbase, hpair]
  have hpν := rising_ne_zero hνm hp
  have hpk := rising_ne_zero hk hp
  rw [← hsplit] at hpk
  have hpn := right_ne_zero_of_mul hpk
  field_simp [hf, hpν, hpn]


-- A form of the summand that cancels factorials, but does not divide by `(x + 1)_k`.
private noncomputable def binomialTerm (m : ℕ) (x p : ℂ) (k : ℕ) : ℂ :=
  ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
    (2 ^ (2 * k) * Ring.choose ((k : ℂ) + p) k)

private lemma binomialTerm_eq {m k : ℕ} (hk : k ≤ m / 2) {x p : ℂ}
    (hp : Ring.choose ((k : ℂ) + p) k ≠ 0) :
    binomialTerm m x p k =
      (ascPochhammer ℂ (m - k)).eval (x + 1 + k) *
        ((ascPochhammer ℂ k).eval (-(m : ℂ) / 2) *
          (ascPochhammer ℂ k).eval ((1 - (m : ℂ)) / 2)) /
        ((m.factorial : ℂ) * (ascPochhammer ℂ k).eval (p + 1)) := by
  have hkm : k ≤ m := by omega
  have hp' : (ascPochhammer ℂ k).eval (p + 1) ≠ 0 := by
    rw [choose_eq_rising_div, show (k : ℂ) + p - k + 1 = p + 1 by ring] at hp
    exact fun h => hp (by rw [h, zero_div])
  rw [binomialTerm, Nat.cast_choose ℂ (show k ≤ m - k by omega),
    choose_eq_rising_div, choose_eq_rising_div, Nat.cast_sub hkm,
    show (m : ℂ) + x - (m - k) + 1 = x + 1 + k by ring,
    show (k : ℂ) + p - k + 1 = p + 1 by ring, half_product (by omega : 2 * k ≤ m),
    show m - k - k = m - 2 * k by omega]
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hf, hp']

-- The cross-multiplied recurrence does not require `x + k + 1` to be nonzero.
private lemma binomialTerm_step {m k : ℕ} (hk : k < m / 2) {x p : ℂ}
    (hp : ∀ j ≤ m / 2, Ring.choose ((j : ℂ) + p) j ≠ 0) :
    (x + k + 1) * (p + k + 1) * binomialTerm m x p (k + 1) =
      ((k : ℂ) - m / 2) * ((k : ℂ) + (1 - (m : ℂ)) / 2) * binomialTerm m x p k := by
  rw [binomialTerm_eq (by omega : k + 1 ≤ m / 2) (hp _ (by omega)),
    binomialTerm_eq hk.le (hp _ hk.le)]
  have hsplit : (ascPochhammer ℂ (m - k)).eval (x + 1 + k) =
      (x + 1 + k) * (ascPochhammer ℂ (m - (k + 1))).eval (x + 1 + (k + 1 : ℕ)) := by
    conv_lhs => rw [show m - k = m - (k + 1) + 1 by omega, ascPochhammer_succ_left,
      eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
    simp [Nat.cast_add, add_assoc]
  have hd : (ascPochhammer ℂ k).eval (p + 1) ≠ 0 := by
    have h := hp k hk.le
    rw [choose_eq_rising_div, show (k : ℂ) + p - k + 1 = p + 1 by ring] at h
    exact fun he => h (by rw [he, zero_div])
  have hd' : p + 1 + k ≠ 0 := by
    have h := hp (k + 1) (by omega)
    rw [choose_eq_rising_div, show ((k + 1 : ℕ) : ℂ) + p - (k + 1 : ℕ) + 1 = p + 1 by ring,
      ascPochhammer_succ_eval] at h
    exact fun he => h (by rw [he, mul_zero, zero_div])
  rw [hsplit, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hd, hd', hf]
  ring

private lemma shifted_sum_mul {m : ℕ} {x p : ℂ} (hp' : p = 1 / 2 - (m : ℂ) - x)
    (hp : ∀ k ≤ m / 2, Ring.choose ((k : ℂ) + p) k ≠ 0) :
    ((x + m / 2) * (x + ((m : ℂ) - 1) / 2)) *
        ∑ k ∈ range (m / 2 + 1), binomialTerm m x p k =
      x * (x + m - 1 / 2) * Ring.choose (x + m) m := by
  let D := (x + m / 2) * (x + ((m : ℂ) - 1) / 2)
  let F (k : ℕ) := (x + k) * (p + k) * binomialTerm m x p k
  have hcoefficient (k : ℕ) :
      D = ((k : ℂ) - m / 2) * ((k : ℂ) + (1 - (m : ℂ)) / 2) - (x + k) * (p + k) := by
    dsimp [D]
    rw [hp']
    ring
  have htel (t : ℕ) (ht : t ≤ m / 2) :
      D * ∑ k ∈ range t, binomialTerm m x p k = F t - F 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, mul_add, ih (by omega), hcoefficient t]
      have hstep := binomialTerm_step (x := x) (show t < m / 2 by omega) hp
      dsimp [F]
      push_cast
      linear_combination -hstep
  have hlast : ((↑(m / 2) : ℂ) - m / 2) * ((↑(m / 2) : ℂ) + (1 - (m : ℂ)) / 2) = 0 := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨n, hn⟩ := he
      have hcast : (m : ℂ) = (n : ℂ) + n := by exact_mod_cast hn
      rw [show m / 2 = n by omega, hcast]
      ring
    · obtain ⟨n, hn⟩ := ho
      have hcast : (m : ℂ) = 2 * (n : ℂ) + 1 := by exact_mod_cast hn
      rw [show m / 2 = n by omega, hcast]
      ring
  have htail : D * binomialTerm m x p (m / 2) = - F (m / 2) := by
    rw [hcoefficient, hlast]
    simp [F]
  change D * (∑ k ∈ range (m / 2 + 1), binomialTerm m x p k) = _
  rw [sum_range_succ, mul_add, htel _ le_rfl, htail,
    show F (m / 2) - F 0 + -F (m / 2) = -F 0 by abel]
  simp only [F, Nat.cast_zero, add_zero, binomialTerm, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.mul_zero, pow_zero, Ring.choose_zero_right, div_one, hp']
  rw [add_comm (m : ℂ) x]
  ring

-- At the integer exceptional argument only the upper endpoint survives: for `k < m / 2`,
-- the upper integer in the numerator binomial is strictly smaller than its lower index.
private lemma shifted_sum_at_neg_cutoff (m : ℕ) :
    (∑ k ∈ range (m / 2 + 1),
      binomialTerm m (-((m / 2 : ℕ) : ℂ)) (1 / 2 - m + ((m / 2 : ℕ) : ℂ)) k) =
      (-1 : ℂ) ^ (m / 2) * ((m - m / 2).choose (m / 2) : ℂ) /
        (2 ^ (2 * (m / 2)) * Ring.choose ((m : ℂ) - ((m / 2 : ℕ) : ℂ) - 3 / 2) (m / 2)) := by
  let n := m / 2
  have hmn : n ≤ m := by dsimp [n]; omega
  have htop : (m : ℂ) + -(n : ℂ) = ((m - n : ℕ) : ℂ) := by rw [Nat.cast_sub hmn]; ring
  have hzero : (∑ k ∈ range n, binomialTerm m (-(n : ℂ)) (1 / 2 - m + n) k) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [binomialTerm, htop, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (show m - n < m - k by have := mem_range.mp hk; omega)]
    simp
  change (∑ k ∈ range (n + 1), binomialTerm m (-(n : ℂ)) (1 / 2 - m + n) k) = _
  rw [sum_range_succ, hzero, zero_add, binomialTerm, htop, Ring.choose_natCast, Nat.choose_self]
  rw [show (n : ℂ) + (1 / 2 - m + n) = -((m : ℂ) - 2 * n - 1 / 2) by ring,
    Ring.choose_neg,
    show (m : ℂ) - 2 * n - 1 / 2 + n - 1 = (m : ℂ) - n - 3 / 2 by ring]
  simp only [Nat.cast_one, mul_one, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one, div_eq_mul_inv, mul_inv_rev, ← inv_pow,
    inv_neg, inv_one]
  ring

/-- **Closed form of the shifted Alzer–Richards binomial sum.** Let $m \ge 1$ be an integer and
$x$ a complex number, write $\binom{z}{k} = z(z-1)\cdots(z-k+1)/k!$ for complex $z$, and assume
$\binom{k-m+1/2-x}{k} \ne 0$ for $0 \le k \le \lfloor m/2 \rfloor$. Put
$$
S(x) = \sum_{k=0}^{\lfloor m/2 \rfloor}
\frac{\binom{m-k}{k} \binom{m+x}{m-k}}{2^{2k} \binom{k-m+1/2-x}{k}}.
$$
If $x \ne -m/2$ and $x \ne (1-m)/2$, then
$S(x) = \frac{x (x+m-1/2)}{(x+m/2)(x+(m-1)/2)} \binom{x+m}{m}$. If $m$ is even and
$x = -m/2$, then $S(x) = \frac{(-1)^{m/2}}{2^m \binom{(m-3)/2}{m/2}}$. If $m$ is odd and
$x = (1-m)/2$, then $S(x) = \frac{(-1)^{(m-1)/2} (m+1)}{2^m \binom{m/2-1}{(m-1)/2}}$.

Source: Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and
Various Related Results*, INTEGERS 25 (2025), Article A61, Corollary 2 (iii), Equation (21). -/
public theorem sum_choose_mul_choose_div_choose_shifted {m : ℕ} (hm : 1 ≤ m) {x : ℂ}
    (hx : ∀ k ≤ m / 2, Ring.choose ((k : ℂ) - m + 1 / 2 - x) k ≠ 0) :
    (x ≠ -(m : ℂ) / 2 → x ≠ (1 - (m : ℂ)) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k) =
        x * (x + m - 1 / 2) / ((x + m / 2) * (x + ((m : ℂ) - 1) / 2)) *
          Ring.choose (x + m) m) ∧
    (Even m → x = -(m : ℂ) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k) =
        (-1 : ℂ) ^ (m / 2) / (2 ^ m * Ring.choose (((m : ℂ) - 3) / 2) (m / 2))) ∧
    (Odd m → x = (1 - (m : ℂ)) / 2 →
      ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
          (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k) =
        (-1 : ℂ) ^ ((m - 1) / 2) * (m + 1) /
          (2 ^ m * Ring.choose ((m : ℂ) / 2 - 1) ((m - 1) / 2))) := by
  let p : ℂ := 1 / 2 - (m : ℂ) - x
  have harg (k : ℕ) : (k : ℂ) - m + 1 / 2 - x = k + p := by dsimp [p]; ring
  simp_rw [harg] at hx ⊢
  change (x ≠ -(m : ℂ) / 2 → x ≠ (1 - (m : ℂ)) / 2 →
      (∑ k ∈ range (m / 2 + 1), binomialTerm m x p k) = _) ∧
    (Even m → x = -(m : ℂ) / 2 → (∑ k ∈ range (m / 2 + 1), binomialTerm m x p k) = _) ∧
    (Odd m → x = (1 - (m : ℂ)) / 2 → (∑ k ∈ range (m / 2 + 1), binomialTerm m x p k) = _)
  refine ⟨?_, ?_, ?_⟩
  · intro h₁ h₂
    have hD₁ : x + (m : ℂ) / 2 ≠ 0 := by intro h; apply h₁; linear_combination h
    have hD₂ : x + ((m : ℂ) - 1) / 2 ≠ 0 := by intro h; apply h₂; linear_combination h
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hD₁ hD₂), mul_comm]
    exact shifted_sum_mul rfl hx
  · rintro ⟨n, hn⟩ he
    have hcut : m / 2 = n := by omega
    have hc : (m : ℂ) = (n : ℂ) + n := by exact_mod_cast hn
    have hx' : x = -(n : ℂ) := by rw [he, hc]; ring
    have hp' : p = 1 / 2 - m + n := by dsimp [p]; rw [hx']; ring
    rw [hx', hp', ← hcut, shifted_sum_at_neg_cutoff, hcut,
      show m - n = n by omega, Nat.choose_self, Nat.cast_one, mul_one,
      show 2 * n = m by omega, show (m : ℂ) - n - 3 / 2 = (m - 3) / 2 by rw [hc]; ring]
  · rintro ⟨n, hn⟩ ho
    have hcut : m / 2 = n := by omega
    have hcut' : (m - 1) / 2 = n := by omega
    have hc : (m : ℂ) = 2 * (n : ℂ) + 1 := by exact_mod_cast hn
    have hx' : x = -(n : ℂ) := by rw [ho, hc]; ring
    have hp' : p = 1 / 2 - m + n := by dsimp [p]; rw [hx']; ring
    rw [hx', hp', ← hcut, shifted_sum_at_neg_cutoff, hcut, hcut',
      show m - n = n + 1 by omega, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
      show (m : ℂ) - n - 3 / 2 = m / 2 - 1 by rw [hc]; ring,
      show m = 2 * n + 1 by omega, pow_succ]
    push_cast
    rw [show 2 * (n : ℂ) + 1 + 1 = (n + 1) * 2 by ring]
    rw [← mul_assoc ((-1 : ℂ) ^ n), mul_right_comm ((2 : ℂ) ^ (2 * n)),
      mul_div_mul_right _ _ (by norm_num : (2 : ℂ) ≠ 0)]

end

end MetaMathlibExt
