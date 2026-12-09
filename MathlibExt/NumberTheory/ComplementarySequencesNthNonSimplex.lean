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
The two binomial comparisons locate the answer in one of three consecutive gaps.
For all orders $1 < k \le 15$ and $n \ge 1$ the same formula holds: for large roots the
rising-factorial bounds still apply, while for small roots it suffices to check the gap
inequalities at the endpoints of the intervals determined by those two comparisons.

## References

* Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025), Article A95,
  pp. 1–26, Section 2.2.6, Theorem 12 and Corollary 5, Equation (9) (p. 15). We use
  Lemma 1, Equation (8) (p. 14), via `ascFactorial_bounds_half` in
  `MathlibExt.NumberTheory.AscFactorialBounds`; the rank of a non-value in a gap is computed by
  `nthNonValue_of_gap` in `MathlibExt.NumberTheory.ComplementarySequences`.
  https://math.colgate.edu/~integers/z95/z95.pdf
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

-- The indexed sequence includes its natural zero at index 0.
private def simplexValue (k j : ℕ) : ℕ := (j + k - 1).choose k

private theorem simplexValue_zero (k : ℕ) (hk : 1 < k) : simplexValue k 0 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

-- Pascal's identity gives the gap used in both orders of the root formula.
private theorem simplexValue_gap (k : ℕ) (hk : 1 < k) (m : ℕ) :
    simplexValue k m + (m + 1) ≤ simplexValue k (m + 1) := by
  have hchoose : m + 1 ≤ (m + k - 1).choose (k - 1) := calc
    m + 1 = (m + 1).choose m := by rw [Nat.choose_symm_add, Nat.choose_one_right]
    _ ≤ (m + k - 1).choose m := Nat.choose_le_choose _ (by omega)
    _ = (m + k - 1).choose (k - 1) := Nat.choose_symm_of_eq_add (by omega)
  unfold simplexValue
  rw [show m + 1 + k - 1 = (m + k - 1) + 1 by omega, Nat.choose_succ_left _ _ (by omega)]
  omega

private theorem simplexValue_strictMono (k : ℕ) (hk : 1 < k) : StrictMono (simplexValue k) :=
  strictMono_nat_of_lt_succ (fun m => by have := simplexValue_gap k hk m; omega)

private theorem simplex_root_bounds (k n : ℕ) (hk : 1 < k) :
    let R := Nat.nthRoot k (k.factorial * n)
    R ^ k ≤ k.factorial * n ∧ k.factorial * n < (R + 1) ^ k :=
  ⟨Nat.pow_nthRoot_le (.inl (by omega)), Nat.lt_pow_nthRoot_add_one (by omega) _⟩

-- Scale the two neighboring values by k! to compare them to the root powers in ℕ.
private theorem simplex_central_bounds (k n R : ℕ) (hR : k / 2 ≤ R)
    (hrlo : R ^ k ≤ k.factorial * n) (hrhi : k.factorial * n < (R + 1) ^ k)
    (hlo : (R - k / 2).ascFactorial k ≤ (R - k / 2 + k / 2) ^ k)
    (hhi : (R - k / 2 + 2 + k / 2 - 1) ^ k ≤ (R - k / 2 + 2).ascFactorial k) :
    simplexValue k (R - k / 2) ≤ n ∧ n < simplexValue k (R - k / 2 + 2) := by
  simp only [Nat.ascFactorial_eq_factorial_mul_choose'] at hlo hhi
  rw [show R - k / 2 + k / 2 = R by omega] at hlo
  rw [show R - k / 2 + 2 + k / 2 - 1 = R + 1 by omega] at hhi
  exact ⟨Nat.le_of_mul_le_mul_left (hlo.trans hrlo) k.factorial_pos,
    Nat.lt_of_mul_lt_mul_left (hrhi.trans_le hhi)⟩

-- With the two outer bounds known, the two tests locate one of three consecutive gaps.
private theorem simplex_formula_of_central_bounds (k n R : ℕ) (hk : 1 < k) (hn : 1 ≤ n)
    (hR : k / 2 ≤ R) (hlo : simplexValue k (R - k / 2) ≤ n)
    (hhi : n < simplexValue k (R - k / 2 + 2)) :
    let t : ℤ := n + R - (k / 2 : ℕ)
    (nthNonValue (simplexValue k) n : ℤ) =
      if ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 then t + 2
      else if t < ((R + (k + 1) / 2).choose k : ℤ) then t
      else t + 1 := by
  intro t
  let h := R - k / 2 + 1
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hidx : h + k - 1 = R + (k + 1) / 2 := by dsimp [h]; omega
  have hidx' : h + 1 + k - 1 = R + (k + 1) / 2 + 1 := by omega
  have hlo' : simplexValue k (h - 1) ≤ n := by simpa [h] using hlo
  have hhi' : n < simplexValue k (h + 1) := hhi
  have ht : (n : ℤ) + h = t + 1 := by
    dsimp only [h, t]
    push_cast [Nat.cast_sub hR]
    omega
  have hfirst : ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 ↔
      simplexValue k (h + 1) ≤ n + h := by
    rw [← hidx', ← ht]
    exact_mod_cast Iff.rfl
  have hsecond : t < ((R + (k + 1) / 2).choose k : ℤ) ↔ n + h ≤ simplexValue k h := by
    rw [← hidx, ← show simplexValue k h = (h + k - 1).choose k from rfl]
    omega
  have hvalue {j : ℕ} (hl : simplexValue k j < n + j) (hu : n + j < simplexValue k (j + 1)) :
      nthNonValue (simplexValue k) n = n + j :=
    nthNonValue_of_gap (simplexValue_strictMono k hk) (simplexValue_zero k hk) hl hu
  simp only [hfirst, hsecond]
  split_ifs with h1 h2
  · have hg := simplexValue_gap k hk (h + 1)
    rw [hvalue (j := h + 1) (by omega) (by omega)]
    push_cast
    omega
  · have hleft : simplexValue k (h - 1) < n + (h - 1) := by
      by_cases hh1 : h = 1
      · simpa [hh1, simplexValue_zero k hk] using (show 0 < n by omega)
      · omega
    have hright : n + (h - 1) < simplexValue k (h - 1 + 1) := by
      rwa [show h - 1 + 1 = h by omega, show n + (h - 1) < simplexValue k h ↔
        n + h ≤ simplexValue k h by omega]
    rw [hvalue hleft hright]
    push_cast [Nat.cast_sub hh]
    omega
  · rw [hvalue (j := h) (by omega) (by omega)]
    push_cast
    omega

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
  intro R
  have hk' : 1 < k := by omega
  have hbase : (k / 2) ^ k ≤ k.factorial := by
    simpa [Nat.one_ascFactorial, Nat.add_comm 1] using (simplex_bounds k hk 1 le_rfl).1
  have hR : k / 2 ≤ R := (Nat.le_nthRoot_iff (by omega)).mpr
    (hbase.trans (Nat.le_mul_of_pos_right _ hn))
  obtain ⟨hlo, hhi⟩ := simplex_root_bounds k n hk'
  have hb : (R - k / 2).ascFactorial k ≤ (R - k / 2 + k / 2) ^ k := by
    by_cases h : R - k / 2 = 0
    · rw [h, Nat.ascFactorial_eq_factorial_mul_choose',
        Nat.choose_eq_zero_of_lt (by omega : 0 + k - 1 < k), mul_zero]
      exact Nat.zero_le _
    · exact (simplex_bounds k hk (R - k / 2) (by omega)).2
  obtain ⟨hl, hu⟩ := simplex_central_bounds k n R hR hlo hhi hb
    (simplex_bounds k hk (R - k / 2 + 2) (by omega)).1
  exact simplex_formula_of_central_bounds k n R hk' hn hR hl hu

-- Each root bin is an integer interval. Cut it at the two decision thresholds;
-- on each nonempty piece it suffices to check the gap at its two endpoints.
private def simplexBinLo (k R : ℕ) : ℤ := max 1 ((R ^ k + k.factorial - 1) / k.factorial : ℕ)

private def simplexBinHi (k R : ℕ) : ℤ := (((R + 1) ^ k - 1) / k.factorial : ℕ)

-- Use the descending-factorial formula so kernel computation needn't expand Pascal's triangle.
private def simplexFastChoose (a k : ℕ) : ℤ := (a.descFactorial k / k.factorial : ℕ)

private theorem simplexFastChoose_eq (a k : ℕ) : simplexFastChoose a k = (a.choose k : ℤ) := by
  rw [simplexFastChoose, Nat.choose_eq_descFactorial_div_factorial]

private def simplexGapOn (k : ℕ) (j lo hi : ℤ) : Prop :=
  lo ≤ hi → 0 ≤ j ∧ simplexFastChoose (j.toNat + k - 1) k < lo + j ∧
    hi + j < simplexFastChoose (j.toNat + 1 + k - 1) k

private instance (k : ℕ) (j lo hi : ℤ) : Decidable (simplexGapOn k j lo hi) := by
  unfold simplexGapOn
  infer_instance

private def simplexBinCertificates (k R : ℕ) : Prop :=
  let h : ℤ := (R : ℤ) - (k / 2 : ℕ) + 1
  let a := simplexFastChoose (R + (k + 1) / 2 + 1) k - h
  let b := simplexFastChoose (R + (k + 1) / 2) k - h
  let lo := simplexBinLo k R
  let hi := simplexBinHi k R
  simplexGapOn k (h + 1) (max lo a) hi ∧
    simplexGapOn k (h - 1) lo (min (min hi (a - 1)) b) ∧
    simplexGapOn k h (max lo (b + 1)) (min hi (a - 1))

private instance (k R : ℕ) : Decidable (simplexBinCertificates k R) := by
  unfold simplexBinCertificates
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel evaluation checks the endpoints in all 16 × 47 order/root bins.
private theorem simplex_small_bins : ∀ (k : Fin 16) (R : Fin 47),
    2 ≤ (k : ℕ) → simplexBinCertificates k R := by
  decide

private theorem simplex_cutoff_le (k : ℕ) (hk : k ≤ 15) :
    (if Even k then (k ^ 2 + 6 - 4 * k) / 4 else (k ^ 2 + 11 - 6 * k) / 4) ≤ 36 := by
  have h : ∀ k : Fin 16,
      (if Even k.val then (k.val ^ 2 + 6 - 4 * k.val) / 4
      else (k.val ^ 2 + 11 - 6 * k.val) / 4) ≤ 36 := by decide
  exact h ⟨k, by omega⟩

private theorem simplex_mem_bin (k n R : ℕ) (hn : 1 ≤ n)
    (hrlo : R ^ k ≤ k.factorial * n) (hrhi : k.factorial * n < (R + 1) ^ k) :
    simplexBinLo k R ≤ n ∧ (n : ℤ) ≤ simplexBinHi k R := by
  have hfac := k.factorial_pos
  have hlo : (R ^ k + k.factorial - 1) / k.factorial < n + 1 := by
    apply (Nat.div_lt_iff_lt_mul hfac).mpr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n]
    omega
  have hhi : n ≤ ((R + 1) ^ k - 1) / k.factorial := by
    apply (Nat.le_div_iff_mul_le hfac).mpr
    rw [Nat.mul_comm n]
    omega
  exact ⟨by unfold simplexBinLo; exact_mod_cast max_le hn (Nat.le_of_lt_succ hlo),
    by unfold simplexBinHi; exact_mod_cast hhi⟩

private theorem simplex_value_of_interval (k n : ℕ) (hk : 1 < k) {j lo hi : ℤ}
    (hgap : simplexGapOn k j lo hi) (hl : lo ≤ n) (hu : (n : ℤ) ≤ hi) :
    (nthNonValue (simplexValue k) n : ℤ) = n + j := by
  obtain ⟨hj, hleft, hright⟩ := hgap (hl.trans hu)
  rw [simplexFastChoose_eq] at hleft hright
  change (simplexValue k j.toNat : ℤ) < lo + j at hleft
  change hi + j < (simplexValue k (j.toNat + 1) : ℤ) at hright
  have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  have hl' : simplexValue k j.toNat < n + j.toNat := by omega
  have hu' : n + j.toNat < simplexValue k (j.toNat + 1) := by omega
  rw [nthNonValue_of_gap (simplexValue_strictMono k hk) (simplexValue_zero k hk) hl' hu',
    Nat.cast_add, hj']

private theorem simplex_formula_small (k n R : ℕ) (hk : 1 < k) (hk' : k ≤ 15) (hR : R ≤ 46)
    (hn : 1 ≤ n) (hrlo : R ^ k ≤ k.factorial * n) (hrhi : k.factorial * n < (R + 1) ^ k) :
    let t : ℤ := n + R - (k / 2 : ℕ)
    (nthNonValue (simplexValue k) n : ℤ) =
      if ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 then t + 2
      else if t < ((R + (k + 1) / 2).choose k : ℤ) then t
      else t + 1 := by
  intro t
  obtain ⟨hl, hu⟩ := simplex_mem_bin k n R hn hrlo hrhi
  have hc : simplexBinCertificates k R := simplex_small_bins ⟨k, by omega⟩ ⟨R, by omega⟩ (by
    change 2 ≤ k
    omega)
  let h : ℤ := (R : ℤ) - (k / 2 : ℕ) + 1
  let a : ℤ := ((R + (k + 1) / 2 + 1).choose k : ℤ) - h
  let b : ℤ := ((R + (k + 1) / 2).choose k : ℤ) - h
  simp only [simplexBinCertificates, simplexFastChoose_eq] at hc
  change simplexGapOn k (h + 1) (max (simplexBinLo k R) a) (simplexBinHi k R) ∧
    simplexGapOn k (h - 1) (simplexBinLo k R) (min (min (simplexBinHi k R) (a - 1)) b) ∧
    simplexGapOn k h (max (simplexBinLo k R) (b + 1)) (min (simplexBinHi k R) (a - 1)) at hc
  have ha : ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 ↔ a ≤ n := by dsimp [a, t, h]; omega
  have hb : t < ((R + (k + 1) / 2).choose k : ℤ) ↔ (n : ℤ) ≤ b := by dsimp [b, t, h]; omega
  have ht : (n : ℤ) + h = t + 1 := by dsimp [h, t]; omega
  simp only [ha, hb]
  split_ifs with h1 h2
  · have he := simplex_value_of_interval k n hk hc.1 (max_le hl h1) hu
    omega
  · have he := simplex_value_of_interval k n hk hc.2.1 hl (le_min (le_min hu (by omega)) h2)
    omega
  · have he := simplex_value_of_interval k n hk hc.2.2 (max_le hl (by omega)) (le_min hu (by omega))
    omega

/-- **Formula for the non-simplex numbers when $k \le 15$.** Let $1 < k \le 15$. For every
integer $n \ge 1$, put $R = \lfloor (k!\, n)^{1/k} \rfloor$ and let
$t = n + R - \lfloor k/2 \rfloor$, an integer. Then the $n$-th positive integer that is not a
$k$-simplex number $\binom{j + k - 1}{k}$ with $j \ge 1$ equals $t + 2$ if
$\binom{R + \lceil k/2 \rceil + 1}{k} \le t + 1$; otherwise it equals $t$ if
$t < \binom{R + \lceil k/2 \rceil}{k}$, and $t + 1$ if not.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Corollary 5. -/
public theorem nthNonValue_simplex_le_fifteen (k : ℕ) (hk : 1 < k) (hk' : k ≤ 15) (n : ℕ)
    (hn : 1 ≤ n) :
    let R := Nat.nthRoot k (k.factorial * n)
    let t : ℤ := n + R - (k / 2 : ℕ)
    (nthNonValue (fun j => (j + k - 1).choose k) n : ℤ) =
      if ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 then t + 2
      else if t < ((R + (k + 1) / 2).choose k : ℤ) then t
      else t + 1 := by
  by_cases hb : 1 < k ∧ k ≤ 5 ∨ k = 7 ∨ k = 9
  · exact nthNonValue_simplex k hb n hn
  intro R
  obtain ⟨hlo, hhi⟩ := simplex_root_bounds k n hk
  by_cases h : R ≤ 46
  · exact simplex_formula_small k n R hk hk' h hn hlo hhi
  have hR : k / 2 ≤ R := by omega
  have hc := simplex_cutoff_le k hk'
  obtain ⟨hl, hu⟩ := simplex_central_bounds k n R hR hlo hhi
    (ascFactorial_bounds_half k (R - k / 2) (by omega)).2
    (ascFactorial_bounds_half k (R - k / 2 + 2) (by omega)).1
  exact simplex_formula_of_central_bounds k n R hk hn hR hl hu

end MetaMathlibExt
