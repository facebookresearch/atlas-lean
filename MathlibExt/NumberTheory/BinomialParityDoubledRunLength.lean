/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence

/-!
# Run length transforms of two binomial parity sums

For every natural number $n$, the sum of the residues of $\binom{n+3k}{6k}\binom{n}{k}$
modulo $2$, for $0 \le k \le n$, is the product of $\lfloor \ell/2 \rfloor+1$ over the lengths
$\ell$ of the runs of ones in the binary expansion of $n$. With the two entries of the first
binomial coefficient reversed, the weight at run length $\ell$ is instead $1$ for even $\ell$ and
$(\ell+1)/2$ for odd $\ell$.

The proof uses the binary digit criterion from Lucas's theorem and tracks the carries in
$n+3k$ and $6k$ from the least significant end. At a zero digit the remaining counts factor
through the initial carry state, so each run contributes independently. In the reversed case,
the six carry counts are compared with the order-four companion representation.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Definition 1,
  Section 2 (equations (3)–(4)), and Theorems 1 (p. 5), 8 (p. 9), and 14 (p. 12).
  Theorem 1 is used via `runLengthTransform_linearRecurrence_eq_linearRep` in
  `MathlibExt.NumberTheory.RunLengthTransformLinearRecurrence`.
  https://math.colgate.edu/~integers/y73/y73.pdf
* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*,
  American Journal of Mathematics 1 (1878), pp. 184–196, 197–240, 289–321.
  The single-digit congruence is used via `Choose.choose_modEq_choose_mod_mul_choose_div_nat`.
-/

namespace MetaMathlibExt

-- The offsets are the carries into the remaining digits of n + 3k and 6k. The two
-- orientations use the same offsets and differ only in which entry is on top.
private def carryChoose (swap : Bool) (x y : ℕ) : ℕ :=
  if swap then y.choose x else x.choose y

private def carryFits (swap : Bool) (x y : ℕ) : Prop :=
  if swap then x ≤ y else y ≤ x

private instance (swap : Bool) (x y : ℕ) : Decidable (carryFits swap x y) :=
  inferInstanceAs (Decidable (if swap then x ≤ y else y ≤ x))

private theorem carryChoose_modEq (swap : Bool) (x y : ℕ) :
    carryChoose swap x y ≡
      carryChoose swap (x % 2) (y % 2) * carryChoose swap (x / 2) (y / 2) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases swap <;> exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem carryChoose_eq_of_lt_two (swap : Bool) (x y : ℕ) (hx : x < 2) (hy : y < 2) :
    carryChoose swap x y = if carryFits swap x y then 1 else 0 := by
  have digits (i j : ℕ) (hi : i < 2) (hj : j < 2) :
      i.choose j = if j ≤ i then 1 else 0 := by
    split_ifs with h
    · exact Nat.choose_eq_one_iff.mpr (by omega)
    · exact Nat.choose_eq_zero_of_lt (by omega)
  cases swap
  · exact digits x y hx hy
  · exact digits y x hy hx

private def parityTerm (swap : Bool) (n k u v : ℕ) : ℕ :=
  (carryChoose swap (n + 3 * k + u) (6 * k + v) * n.choose k) % 2

private theorem parityTerm_step (swap : Bool) (n k u v a b : ℕ) (ha : a < 2) (hb : b < 2) :
    parityTerm swap (2 * n + a) (2 * k + b) u v =
      if b ≤ a ∧ carryFits swap ((a + 3 * b + u) % 2) ((6 * b + v) % 2) then
        parityTerm swap n k ((a + 3 * b + u) / 2) ((6 * b + v) / 2)
      else 0 := by
  have hcarry := carryChoose_modEq swap (2 * n + a + 3 * (2 * k + b) + u)
    (6 * (2 * k + b) + v)
  have hinput := carryChoose_modEq false (2 * n + a) (2 * k + b)
  rw [show (2 * n + a + 3 * (2 * k + b) + u) % 2 = (a + 3 * b + u) % 2 by omega,
    show (6 * (2 * k + b) + v) % 2 = (6 * b + v) % 2 by omega,
    show (2 * n + a + 3 * (2 * k + b) + u) / 2 = n + 3 * k + (a + 3 * b + u) / 2 by omega,
    show (6 * (2 * k + b) + v) / 2 = 6 * k + (6 * b + v) / 2 by omega] at hcarry
  rw [show (2 * n + a) % 2 = a by omega, show (2 * k + b) % 2 = b by omega,
    show (2 * n + a) / 2 = n by omega, show (2 * k + b) / 2 = k by omega] at hinput
  unfold parityTerm
  change (2 * n + a).choose (2 * k + b) ≡ a.choose b * n.choose k [MOD 2] at hinput
  rw [show _ % 2 = _ % 2 from hcarry.mul hinput,
    carryChoose_eq_of_lt_two swap _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    show a.choose b = if b ≤ a then 1 else 0 from carryChoose_eq_of_lt_two false a b ha hb]
  by_cases hi : b ≤ a <;>
    by_cases hc : carryFits swap ((a + 3 * b + u) % 2) ((6 * b + v) % 2) <;> simp [hi, hc]

private def parityCount (swap : Bool) (n u v : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm swap n k u v

-- Split the summation index by its low bit. The extra index used when a = 0 has zero weight.
private theorem parityCount_step (swap : Bool) (n u v a : ℕ) (ha : a < 2) :
    parityCount swap (2 * n + a) u v =
      (if carryFits swap ((a + u) % 2) (v % 2) then
        parityCount swap n ((a + u) / 2) (v / 2) else 0) +
      (if a = 1 ∧ carryFits swap ((a + 3 + u) % 2) ((6 + v) % 2) then
        parityCount swap n ((a + 3 + u) / 2) ((6 + v) / 2) else 0) := by
  have hpadded : parityCount swap (2 * n + a) u v =
      ∑ k ∈ Finset.range ((n + 1) * 2), parityTerm swap (2 * n + a) k u v := by
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · rw [show (n + 1) * 2 = (2 * n + 1) + 1 by omega, Finset.sum_range_succ]
      simp [parityCount, parityTerm]
    · rw [parityCount, show 2 * n + 1 + 1 = (n + 1) * 2 by omega]
  rw [hpadded, ← Fin.sum_univ_eq_sum_range]
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [← e.sum_comp (fun k => parityTerm swap (2 * n + a) k u v), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1]
  have heven (k : ℕ) := parityTerm_step swap n k u v a 0 ha (by decide)
  simp only [Nat.zero_le, true_and, Nat.mul_zero, add_zero, Nat.zero_add] at heven
  simp only [heven, parityTerm_step swap n _ u v a 1 ha (by decide), Nat.mul_one,
    Finset.sum_add_distrib]
  have h : 1 ≤ a ↔ a = 1 := by omega
  simp only [h, parityCount, ← Fin.sum_univ_eq_sum_range, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

-- In order, the states have carries (0,0), (2,3), and (1,1).
private def counts (n : ℕ) : ℕ × ℕ × ℕ :=
  (parityCount false n 0 0, parityCount false n 2 3, parityCount false n 1 1)

private theorem counts_step (n a : ℕ) (ha : a < 2) :
    counts (2 * n + a) =
      if a = 1 then ((counts n).1 + (counts n).2.1, (counts n).2.2, (counts n).2.1)
      else ((counts n).1, 0, (counts n).1) := by
  simp only [counts, parityCount_step false n _ _ a ha]
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl <;> norm_num [carryFits]

-- After c consecutive ones, the three states have weights 1, ⌈c/2⌉, and ⌊c/2⌋.
private theorem counts_eq_runs (n c : ℕ) :
    (counts n).1 + ((c + 1) / 2) * (counts n).2.1 + (c / 2) * (counts n).2.2 =
      ((bitRunLengths (Nat.digits 2 n) c).map fun i => i / 2 + 1).prod := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      -- Only k = 0 remains. The residual choices are (0,0), (2,3), and (1,1).
      have hzero : counts 0 = (1, 0, 1) := by decide
      by_cases hc : c = 0 <;> simp [hzero, bitRunLengths, hc]
      omega
    let a := n % 2
    let m := n / 2
    have ha : a < 2 := Nat.mod_lt _ (by decide)
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hn' : 2 * m + a = n := by omega
    have hd : Nat.digits 2 n = a :: Nat.digits 2 m := Nat.digits_def' (by decide) (by omega)
    rw [hd, ← hn', counts_step m a ha]
    by_cases h : a = 1
    · simp only [h, ite_true, bitRunLengths]
      rw [← ih m hm (c + 1), show (c + 1 + 1) / 2 = c / 2 + 1 by omega]
      ring
    · simp only [h, ite_false, bitRunLengths]
      by_cases hc : c = 0
      · simpa [hc] using ih m hm 0
      · rw [ite_eq_right hc, List.map_cons, List.prod_cons, ← ih m hm 0]
        simp only [Nat.zero_add, Nat.zero_div, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
        ring

/-- **Sum of $\binom{n+3k}{6k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+3k}{6k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence
$S(i) = \lfloor i / 2 \rfloor + 1$ of doubled positive integers $1, 1, 2, 2, 3, 3, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 8. -/
public theorem runLengthTransform_choose_add_three_mul_six_mul_doubled (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 3 * k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (i / 2 + 1 : ℤ)) n := by
  have h : parityCount false n 0 0 =
      ((bitRunLengths (Nat.digits 2 n) 0).map fun i => i / 2 + 1).prod := by
    simpa [counts] using counts_eq_runs n 0
  change (parityCount false n 0 0 : ℤ) = _
  rw [h, Nat.cast_list_prod, List.map_map, runLengthTransform, binaryRunLengths]
  simp [Function.comp_def]

-- The (top, bottom) offsets are (0,0), (3,2), (1,1), (4,3), (0,1), and (2,2).
private def alternatingCounts (n : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  (parityCount true n 0 0, parityCount true n 2 3, parityCount true n 1 1,
   parityCount true n 3 4, parityCount true n 1 0, parityCount true n 2 2)

private theorem alternatingCounts_step (n a : ℕ) (ha : a < 2) :
    alternatingCounts (2 * n + a) =
      let (s₀, s₁, s₂, s₃, s₄, s₅) := alternatingCounts n
      if a = 1 then (s₁, s₂ + s₃, s₄ + s₁, s₅, s₄, s₃) else (s₀, s₂, s₀, 0, 0, s₂) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  simp only [alternatingCounts, parityCount_step true n _ _ a ha]
  rcases ha' with rfl | rfl <;> norm_num [carryFits]

private def alternatingWeight (i : ℕ) : ℤ :=
  if Even i then 1 else (i / 2 + 1 : ℤ)

private theorem alternatingWeight_add_four (i : ℕ) :
    alternatingWeight (i + 4) = 2 * alternatingWeight (i + 2) - alternatingWeight i := by
  simp only [alternatingWeight, Nat.even_iff, show (i + 4) % 2 = i % 2 by omega,
    show (i + 2) % 2 = i % 2 by omega]
  split <;> omega

private def alternatingCoeffs (i : Fin 4) : ℤ :=
  if (i : ℕ) = 1 then 2 else if (i : ℕ) = 3 then -1 else 0

private theorem alternatingWeight_recurrence (m : ℕ) (hm : 3 ≤ m) :
    alternatingWeight (m + 1) =
      ∑ i : Fin 4, alternatingCoeffs i * alternatingWeight (m - i) := by
  have h := alternatingWeight_add_four (m - 3)
  rw [show m - 3 + 4 = m + 1 by omega, show m - 3 + 2 = m - 1 by omega] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [alternatingCoeffs, Fin.val_succ, Fin.val_zero]
  omega

open Matrix in
private def alternatingMatrix (b : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if b = 0 then Matrix.of fun i j => if j = 0 then alternatingWeight i else 0
  else Matrix.of fun i j =>
    if (i : ℕ) < 3 then (if (j : ℕ) = i + 1 then 1 else 0) else alternatingCoeffs (Fin.rev j)

-- The column stores the four weights following a run of c ones.
private def alternatingColumn (c : ℕ) (i : Fin 4) : ℤ := alternatingWeight (c + i)

open Matrix in
private theorem alternatingMatrix_zero (c : ℕ) :
    alternatingMatrix 0 *ᵥ alternatingColumn c = alternatingWeight c • alternatingColumn 0 := by
  funext i
  simp [alternatingMatrix, alternatingColumn, mulVec_apply_eq_sum, mul_comm]

open Matrix in
private theorem alternatingMatrix_one (c : ℕ) :
    alternatingMatrix 1 *ᵥ alternatingColumn c = alternatingColumn (c + 1) := by
  funext i
  have h := alternatingWeight_add_four c
  fin_cases i <;> norm_num [alternatingMatrix, alternatingColumn, mulVec_apply_eq_sum,
    Fin.sum_univ_succ, alternatingCoeffs, Fin.rev, Nat.add_assoc]
  omega

open Matrix in
private def alternatingValue (bs : List ℕ) (c : ℕ) : ℤ :=
  (((bs.reverse.map alternatingMatrix).prod) *ᵥ alternatingColumn c) 0

private theorem alternatingValue_nil (c : ℕ) : alternatingValue [] c = alternatingWeight c := by
  simp [alternatingValue, alternatingColumn]

open Matrix in
private theorem alternatingValue_cons_zero (bs : List ℕ) (c : ℕ) :
    alternatingValue (0 :: bs) c = alternatingWeight c * alternatingValue bs 0 := by
  simp only [alternatingValue, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec,
    alternatingMatrix_zero, mulVec_smul, Pi.smul_apply, smul_eq_mul]

open Matrix in
private theorem alternatingValue_cons_one (bs : List ℕ) (c : ℕ) :
    alternatingValue (1 :: bs) c = alternatingValue bs (c + 1) := by
  simp only [alternatingValue, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mulVec_mulVec,
    alternatingMatrix_one]

open Matrix in
private theorem alternatingValue_add_four (bs : List ℕ) (c : ℕ) :
    alternatingValue bs (c + 4) = 2 * alternatingValue bs (c + 2) - alternatingValue bs c := by
  have hcol : alternatingColumn (c + 4) = (2 : ℤ) • alternatingColumn (c + 2) -
      alternatingColumn c := by
    funext i
    simpa only [alternatingColumn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.add_right_comm]
      using alternatingWeight_add_four (c + i)
  simp only [alternatingValue, hcol, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]

-- The six carry counts are linear combinations of the four companion-matrix evaluations.
private theorem alternatingCounts_eq_linearValue (n : ℕ) :
    alternatingCounts n =
      let t := alternatingValue (Nat.digits 2 n)
      (t 0, t 1, t 0, t 2 - t 0, 0, t 3 - t 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.digits_zero, alternatingValue_nil]
      decide
    let a := n % 2
    let m := n / 2
    have ha : a < 2 := Nat.mod_lt _ (by decide)
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hn' : 2 * m + a = n := by omega
    have hd : Nat.digits 2 n = a :: Nat.digits 2 m := Nat.digits_def' (by decide) (by omega)
    rw [hd, ← hn', alternatingCounts_step m a ha, ih m hm]
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · norm_num [h, alternatingValue_cons_zero, alternatingWeight, Nat.even_iff]
      omega
    · simp only [h, ↓reduceIte, alternatingValue_cons_one, Prod.mk.injEq]
      norm_num [alternatingValue_add_four]
      omega

open Matrix in
/-- **Rampersad–Wiebe Theorem 14.** Let $T$ be the run length transform of the sequence $S$ with
$S(i) = 1$ for even $i$ and $S(i) = (i + 1)/2$ for odd $i$, i.e. of $1, 1, 1, 2, 1, 3, 1, 4, \dots$.
Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{6k}{n + 3k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 14. -/
public theorem runLengthTransform_choose_six_mul_alternating (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((6 * k).choose (n + 3 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if Even i then 1 else (i / 2 + 1 : ℤ)) n := by
  change (alternatingCounts n).1 = runLengthTransform alternatingWeight n
  rw [runLengthTransform_linearRecurrence_eq_linearRep 3 alternatingCoeffs alternatingWeight
    (by decide) alternatingWeight_recurrence n]
  have hcolumn : alternatingColumn 0 = (fun i : Fin 4 => alternatingWeight i) := by
    funext i
    simp [alternatingColumn]
  have h := congrArg Prod.fst (alternatingCounts_eq_linearValue n)
  change _ = alternatingValue (Nat.digits 2 n) 0 at h
  unfold alternatingValue alternatingMatrix at h
  simpa only [hcolumn, single_one_dotProduct] using h

end MetaMathlibExt
