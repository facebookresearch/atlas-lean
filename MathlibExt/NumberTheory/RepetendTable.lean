/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Long division of a proper fraction

The long division of a proper fraction `m / n` in a base `b ≥ 1`, with remainders
`c_j = m b^j mod n` and digits `r_j = ⌊b c_j / n⌋`, satisfies
`m / n = ∑_{i<k} r_i / b^(i+1) + c_k / (n b^k)` for every `k`, and `r_j n = b c_j - c_{j+1}`
(`MetaMathlibExt.long_division_remainder_expansion`; its docstring gives the source).

For a natural base `B ≥ 2`, proper fraction `x / N` with `x < N`, and positive natural numbers
`d` and `k`, suppose the digits of `x / N` have period `d * k`. The sum `S` of the `d` blocks of
`k` digits and the sum `R` of their starting remainders satisfy `S * N = R * (B ^ k - 1)`.
If `B ^ k - 1` and `N` are coprime, then `B ^ k - 1` divides `S`. The period need not be minimal;
no coprimality of `B` and `N` or of `x` and `N` is required.

## Proof outline

Since `m b^(j+1) = b (m b^j)`, the next remainder is `c_{j+1} = b c_j mod n`, so the division of
`b c_j` by `n` reads `n r_j + c_{j+1} = b c_j`. This gives the second identity. The first one
follows by induction on `k`: for `k = 0` it is `m / n = c_0 / n`, where `c_0 = m` because
`m < n`, and dividing the step identity by `n b^(k+1)` gives
`c_k / (n b^k) = r_k / b^(k+1) + c_{k+1} / (n b^(k+1))`.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
  Article A26, p. 5, Lemma 5, and pp. 26–27, Theorem 9(a)–(b).
  https://math.colgate.edu/~integers/z26/z26.pdf
* Joseph Lewittes, *Midy's Theorem for Periodic Decimals*, INTEGERS 7 (2007), Article A02,
  p. 6, Theorem 1 and the coprimality implication of Theorem 2.
  https://math.colgate.edu/~integers/h2/h2.pdf
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Long division of a proper fraction.** Let $m < n$ be natural numbers and $b \ge 1$. For
$j \ge 0$ let $c_j = m b^j \bmod n$ (the remainders of the long division of $m/n$ in base $b$) and
$r_j = \lfloor b c_j / n \rfloor$ (its digits). Then for every $k \ge 0$
$$\frac{m}{n} = \sum_{i<k} \frac{r_i}{b^{i+1}} + \frac{c_k}{n b^k},$$
and $r_j n = b c_j - c_{j+1}$ for every $j \ge 0$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 5 (`integers-2025-A26-lem-5`). -/
theorem long_division_remainder_expansion (m n b : ℕ) (hmn : m < n) (hb : 0 < b) :
    let c : ℕ → ℕ := fun j => m * b ^ j % n
    let r : ℕ → ℕ := fun j => b * c j / n
    (∀ k : ℕ, (m : ℚ) / n =
      ∑ i ∈ Finset.range k, (r i : ℚ) / (b : ℚ) ^ (i + 1) + (c k : ℚ) / ((n : ℚ) * (b : ℚ) ^ k)) ∧
    ∀ j : ℕ, r j * n = b * c j - c (j + 1) := by
  intro c r
  -- One step of the long division: `b c_j = n r_j + c_{j+1}`.
  have hstep (j : ℕ) : n * r j + c (j + 1) = b * c j := by
    have hc : c (j + 1) = b * c j % n := by
      simp only [c]
      rw [Nat.mul_mod_mod, pow_succ, mul_comm b, mul_assoc]
    rw [hc]
    exact Nat.div_add_mod (b * c j) n
  refine ⟨fun k => ?_, fun j => ?_⟩
  · have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    induction k with
    | zero =>
      have hc0 : c 0 = m := by simp [c, Nat.mod_eq_of_lt hmn]
      simp [hc0]
    | succ k ih =>
      have hq : (n : ℚ) * r k + c (k + 1) = b * c k := by exact_mod_cast hstep k
      rw [Finset.sum_range_succ, ih, add_assoc]
      congr 1
      field_simp
      linear_combination (-(b : ℚ) ^ k) * hq
  · have h := hstep j
    rw [mul_comm]
    omega

/-- **Block sums of a repetend.** Let $B \ge 2$, $N$, $x < N$, $d \ge 1$ and $k \ge 1$ be natural
numbers, and let $a_i = \lfloor xB^{i+1}/N \rfloor \bmod B$ be the $i$-th base-$B$ digit of $x/N$.
Suppose $a_{i+dk} = a_i$ for every natural number $i$. Let
$S = \sum_{j<d} \sum_{i<k} a_{jk+i} B^{k-1-i}$ be the sum of the first $d$ blocks of $k$ digits,
each read as a base-$B$ number, and let $R = \sum_{j<d} (xB^{jk} \bmod N)$. Then
$SN = R(B^k - 1)$, and if $B^k - 1$ is coprime to $N$, then $B^k - 1$ divides $S$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 9 (`integers-2025-A26-thm-9`). -/
theorem repetend_block_sum_eq (B N x d k : ℕ) (hB : 2 ≤ B) (hx : x < N) (hd : 0 < d)
    (hk : 0 < k)
    (hper : ∀ i, x * B ^ (i + d * k + 1) / N % B = x * B ^ (i + 1) / N % B) :
    let a : ℕ → ℕ := fun i => x * B ^ (i + 1) / N % B
    let S := ∑ j ∈ Finset.range d, ∑ i ∈ Finset.range k, a (j * k + i) * B ^ (k - 1 - i)
    let R := ∑ j ∈ Finset.range d, x * B ^ (j * k) % N
    S * N = R * (B ^ k - 1) ∧ (Nat.Coprime (B ^ k - 1) N → B ^ k - 1 ∣ S) := by
  intro a S R
  let c (j : ℕ) := x * B ^ j % N
  let block (j l : ℕ) := ∑ i ∈ Finset.range l, a (j + i) * B ^ (l - 1 - i)
  have hN : 0 < N := (Nat.zero_le x).trans_lt hx
  have hB₀ : 0 < B := by omega
  have hc (j : ℕ) : c j < N := Nat.mod_lt _ hN
  have hdigit (j : ℕ) : a j = B * c j / N := by
    have hlt : B * c j / N < B :=
      (Nat.div_lt_iff_lt_mul hN).2 (Nat.mul_lt_mul_of_pos_left (hc j) hB₀)
    have hexpand : x * B ^ (j + 1) = B * c j + (x * B ^ j / N * B) * N := calc
      _ = B * (x * B ^ j) := by rw [pow_succ]; ac_rfl
      _ = B * (N * (x * B ^ j / N) + c j) := congrArg (B * ·) (Nat.div_add_mod _ _).symm
      _ = _ := by rw [mul_add]; ac_rfl
    change x * B ^ (j + 1) / N % B = _
    rw [hexpand, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hstep (j : ℕ) : a j * N + c (j + 1) = c j * B := by
    have hrem : c (j + 1) = B * c j % N := by
      simp only [c]
      rw [Nat.mul_mod_mod, pow_succ, mul_comm B, mul_assoc]
    have hle : c (j + 1) ≤ B * c j := by rw [hrem]; exact Nat.mod_le _ _
    rw [hdigit, (long_division_remainder_expansion x N B hx hB₀).2 j]
    exact (Nat.sub_add_cancel hle).trans (mul_comm B _)
  -- Read a finite digit block by taking the first digit and shifting the rest by one place.
  have hblock (l j : ℕ) : block j l * N + c (j + l) = c j * B ^ l := by
    induction l generalizing j with
    | zero => simp [block]
    | succ l ih =>
      have hcons : block j (l + 1) = block (j + 1) l + a j * B ^ l := by
        simp only [block, Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, add_zero]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show j + (i + 1) = j + 1 + i by omega, show l - (i + 1) = l - 1 - i by omega]
      calc
        _ = (a j * N + c (j + 1)) * B ^ l := by
          rw [hcons, show j + (l + 1) = j + 1 + l by omega, add_mul, add_comm
            (block (j + 1) l * N), add_assoc, ih, add_mul, mul_right_comm (a j)]
        _ = _ := by rw [hstep, pow_succ]; ac_rfl
  -- Equal digit blocks of length `N` determine their initial remainders: the terminal
  -- remainders are strictly below `B ^ N`, so taking quotients recovers the initial ones.
  have hclose : c (d * k) = c 0 := by
    have hsame : block (d * k) N = block 0 N := by
      apply Finset.sum_congr rfl
      intro i _
      rw [add_comm (d * k) i, zero_add, show a (i + d * k) = a i from hper i]
    have heq : c (N + d * k) + c 0 * B ^ N = c N + c (d * k) * B ^ N := by
      rw [← hblock N 0, ← hblock N (d * k), hsame, zero_add, add_comm (N) (d * k)]
      ac_rfl
    have hpow : ∀ j, c j < B ^ N := fun j => (hc j).trans (Nat.lt_pow_self (by omega))
    have hquot := congrArg (· / B ^ N) heq
    simpa only [Nat.add_mul_div_right _ _ (pow_pos hB₀ _), Nat.div_eq_of_lt (hpow _), zero_add]
      using hquot.symm
  have hcycle : (∑ j ∈ Finset.range d, c ((j + 1) * k)) = R := by
    let f (j : ℕ) := c (j * k)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    change (∑ j ∈ Finset.range (m + 1), f (j + 1)) = ∑ j ∈ Finset.range (m + 1), f j
    rw [Finset.sum_range_succ (fun j => f (j + 1)), Finset.sum_range_succ' f]
    change _ + c ((m + 1) * k) = _ + c (0 * k)
    rw [hclose, zero_mul]
  have hsum : S * N + R = R * B ^ k := calc
    _ = ∑ j ∈ Finset.range d, (block (j * k) k * N + c ((j + 1) * k)) := by
      rw [← hcycle, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ∑ j ∈ Finset.range d, c (j * k) * B ^ k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [add_mul, one_mul, hblock]
    _ = _ := (Finset.sum_mul ..).symm
  have heq : S * N = R * (B ^ k - 1) := by
    have hpow : (B ^ k - 1).succ = B ^ k :=
      Nat.sub_add_cancel ((by omega : 1 ≤ B).trans (Nat.le_pow hk))
    apply Nat.add_right_cancel (m := R)
    rw [hsum, ← Nat.mul_succ, hpow]
  exact ⟨heq, fun h => h.dvd_of_dvd_mul_right (heq ▸ Nat.dvd_mul_left _ _)⟩

end MetaMathlibExt
