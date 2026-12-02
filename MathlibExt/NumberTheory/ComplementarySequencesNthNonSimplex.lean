/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.NthRoot.Defs
public import MathlibExt.NumberTheory.ComplementarySequences
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import MathlibExt.NumberTheory.AscFactorialBounds

/-!
# Complement of the simplex numbers

For $1 < k \le 5$, $k = 7$ or $k = 9$, and $n \ge 1$, one integer $k$-th root locates the
$n$-th positive integer outside the $k$-simplex numbers $\binom{j + k - 1}{k}$, $j \ge 1$.
The rising-factorial bounds place a power function between successive simplex numbers.
The interleaving formula then leaves two binomial comparisons to choose among three answers.

## References

* Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025), Article A95,
  pp. 1–26, Section 2.2.6, Theorem 12, Equation (9) (p. 15). The proof uses Lemma 1,
  Equation (8) (p. 14), via `ascFactorial_bounds_half` in
  `MathlibExt.NumberTheory.AscFactorialBounds`, and Theorem 3 (p. 7) via
  `nthNonValue_eq_interleave` in `MathlibExt.NumberTheory.ComplementarySequences`.
* J. Lambek and L. Moser, *Inverse and complementary sequences of natural numbers*,
  American Mathematical Monthly 61 (1954), pp. 454–458, for the complementary-sequence
  method underlying Wu's interleaving formula.
-/

namespace MetaMathlibExt

-- The orders in Theorem 12 satisfy the bounds even below Lemma 1's cutoff.
private theorem simplex_bounds (k : ℕ) (hk : 1 < k ∧ k ≤ 5 ∨ k = 7 ∨ k = 9) (m : ℕ)
    (hm : 1 ≤ m) :
    (m + k / 2 - 1) ^ k ≤ m.ascFactorial k ∧ m.ascFactorial k ≤ (m + k / 2) ^ k := by
  let cutoff := if Even k then (k ^ 2 + 6 - 4 * k) / 4 else (k ^ 2 + 11 - 6 * k) / 4
  by_cases h : cutoff ≤ m
  · exact ascFactorial_bounds_half k m h
  · have hsmall : ∀ j : Fin cutoff, 1 ≤ j.val →
        (j.val + k / 2 - 1) ^ k ≤ j.val.ascFactorial k ∧
          j.val.ascFactorial k ≤ (j.val + k / 2) ^ k := by
      have horders : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 9 := by omega
      rcases horders with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hsmall ⟨m, Nat.lt_of_not_ge h⟩ hm

/-- **Formula for the non-simplex numbers.** Let $k$ satisfy $1 < k \le 5$, $k = 7$ or $k = 9$.
For every integer $n \ge 1$, put $R = \lfloor (k!\, n)^{1/k} \rfloor$ and let
$t = n + R - \lfloor k/2 \rfloor$, an integer. Then the $n$-th positive integer that is not a
$k$-simplex number $\binom{j + k - 1}{k}$ with $j \ge 1$ equals $t + 2$ if
$\binom{R + \lceil k/2 \rceil + 1}{k} \le t + 1$; otherwise it equals $t$ if
$t < \binom{R + \lceil k/2 \rceil}{k}$, and $t + 1$ if not.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Theorem 12, Equation (9). -/
public theorem nthNonValue_simplex (k : ℕ) (hk : 1 < k ∧ k ≤ 5 ∨ k = 7 ∨ k = 9) (n : ℕ)
    (hn : 1 ≤ n) :
    let R := Nat.nthRoot k (k.factorial * n)
    let t : ℤ := n + R - (k / 2 : ℕ)
    (nthNonValue (fun j => (j + k - 1).choose k) n : ℤ) =
      if ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 then t + 2
      else if t < ((R + (k + 1) / 2).choose k : ℤ) then t
      else t + 1 := by
  intro R t
  let f (m : ℕ) := (m + k - 1).choose k
  let α (m : ℕ) : ℝ := ((m + k / 2 - 1 : ℕ) : ℝ) ^ k / k.factorial
  let r (x : ℕ) := Nat.nthRoot k (k.factorial * x)
  let h (x : ℕ) := r x - k / 2 + 1
  have hkpos : 0 < k := by omega
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hf1 : 1 ≤ f 1 := by
    dsimp only [f]
    rw [show 1 + k - 1 = k by omega, Nat.choose_self]
  have hgap (m : ℕ) (_ : 1 ≤ m) : f m + m ≤ f (m + 1) := by
    have hchoose : m + 1 ≤ (m + k - 1).choose (k - 1) := calc
      m + 1 = (m + 1).choose m := by rw [Nat.choose_symm_add, Nat.choose_one_right]
      _ ≤ (m + k - 1).choose m := Nat.choose_le_choose _ (by omega)
      _ = (m + k - 1).choose (k - 1) := Nat.choose_symm_of_eq_add (by omega)
    dsimp only [f]
    rw [show m + 1 + k - 1 = (m + k - 1) + 1 by omega, Nat.choose_succ_left _ _ hkpos]
    omega
  have hscaled (m : ℕ) : m.ascFactorial k = f m * k.factorial :=
    (Nat.ascFactorial_eq_factorial_mul_choose' m k).trans (mul_comm _ _)
  have hα (m : ℕ) (hm : 2 ≤ m) : (f (m - 1) : ℝ) ≤ α m ∧ α m ≤ f m := by
    have hlo := (simplex_bounds k hk (m - 1) (by omega)).2
    rw [hscaled, show m - 1 + k / 2 = m + k / 2 - 1 by omega] at hlo
    have hhi := (simplex_bounds k hk m (by omega)).1
    rw [hscaled] at hhi
    dsimp only [α]
    exact ⟨(le_div_iff₀ hfac).mpr (by exact_mod_cast hlo),
      (div_le_iff₀ hfac).mpr (by exact_mod_cast hhi)⟩
  -- The first rising-factorial bound ensures that the shifted root is a positive index.
  have hbase : (k / 2) ^ k ≤ k.factorial := by
    have hb := (simplex_bounds k hk 1 le_rfl).1
    rwa [Nat.one_ascFactorial, Nat.add_comm 1, Nat.add_sub_cancel] at hb
  have hroot (x : ℕ) (hx : 1 ≤ x) : k / 2 ≤ r x := by
    apply (Nat.le_nthRoot_iff hkpos.ne').mpr
    exact hbase.trans (Nat.le_mul_of_pos_right _ hx)
  have hh (x : ℕ) (hx : 1 ≤ x) : 1 ≤ h x ∧ α (h x) ≤ x ∧ (x : ℝ) < α (h x + 1) := by
    have hr := hroot x hx
    have hlo : r x ^ k ≤ k.factorial * x := Nat.pow_nthRoot_le (.inl hkpos.ne')
    have hhi : k.factorial * x < (r x + 1) ^ k := Nat.lt_pow_nthRoot_add_one hkpos.ne' _
    refine ⟨by dsimp only [h]; omega, (div_le_iff₀ hfac).mpr ?_, (lt_div_iff₀ hfac).mpr ?_⟩
    · rw [show h x + k / 2 - 1 = r x by dsimp only [h]; omega]
      exact_mod_cast (mul_comm k.factorial x ▸ hlo)
    · rw [show h x + 1 + k / 2 - 1 = r x + 1 by dsimp only [h]; omega]
      exact_mod_cast (mul_comm k.factorial x ▸ hhi)
  have hR : k / 2 ≤ R := hroot n hn
  have hshift : h n = R - k / 2 + 1 := rfl
  have hidx : f (h n) = (R + (k + 1) / 2).choose k := by
    dsimp only [f]
    rw [show h n + k - 1 = R + (k + 1) / 2 by omega]
  have hidx' : f (h n + 1) = (R + (k + 1) / 2 + 1).choose k := by
    dsimp only [f]
    rw [show h n + 1 + k - 1 = R + (k + 1) / 2 + 1 by omega]
  have hsum : ((n + h n : ℕ) : ℤ) = t + 1 := by
    change ((n + h n : ℕ) : ℤ) = (n : ℤ) + (R : ℤ) - (k / 2 : ℕ) + 1
    rw [hshift]
    push_cast [Nat.cast_sub (show k / 2 ≤ R from hR)]
    omega
  have hfirst : ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 ↔ f (h n + 1) ≤ n + h n := by
    rw [← hidx', ← hsum, Nat.cast_le]
  have hsecond : t < ((R + (k + 1) / 2).choose k : ℤ) ↔ n + h n ≤ f (h n) := by
    rw [← hidx]
    omega
  change (nthNonValue f n : ℤ) = _
  rw [nthNonValue_eq_interleave f hf1 hgap α hα h hh n hn]
  simp only [hfirst, hsecond]
  have hpos : 1 ≤ n + h n := by omega
  split_ifs <;> push_cast [Nat.cast_sub hpos] <;> omega

end MetaMathlibExt
