/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
public import MathlibExt.NumberTheory.PellNumberRecurrence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Convolution of an even number of consecutive Fibonacci step sequences

The denominator identity for the Fibonacci step generating functions writes each
consecutive difference as a monomial times the product of the pair. Multiplying these
identities over the pairs expresses the product of the differences as a monomial times
the product of all `2 * l` consecutive generating functions. Comparing coefficients,
identified with the composition sums `compProdSum`, gives the even convolution identity for
`l, m ≥ 1` and `n ≥ l * (m + l - 1)`. The four-fold specialization of orders 2, 3, 4 and 5
has an explicit linear expression in the four sequences for `n ≥ 5`. The same coefficient
method gives the Pell–Fibonacci–tribonacci triple convolution for every natural number `n`.

## References

Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29. The even
convolution is Theorem 35, equation (38) (p. 21); the four-fold convolution is Theorem 32
(p. 20). The four-fold identity is proved here by clearing the four generating-function
denominators (§1, p. 2) and comparing coefficients; the source derives it from Theorem 31,
equation (36), with $m = 2$.
<https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=20>.
The Pell–Fibonacci–tribonacci identity is Corollary 23, equation (27) (p. 15),
<https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=15>. Its proof
here clears three denominators directly, as in the four-fold proof `fibStepGF_four` below;
the Pell denominator uses the recurrence in Theorem 21 (p. 14), by the same coefficient argument
as for `jacGF_denom` in `FibStepConvolutionSumJacobsthalMulTrib`. The paper instead starts
from Theorem 21 and uses a Pell–tribonacci convolution.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Sums over compositions.** Given integer sequences $a_0, \dots, a_{r-1}$ and a natural
number $n$, the sum over the compositions $K(r, n)$ of $n$ into $r$ nonnegative parts is the
sum, over all $(k_0, \dots, k_{r-1}) \in \mathbb{N}^r$ with $k_0 + \dots + k_{r-1} = n$, of
$\prod_{i=0}^{r-1} a_i(k_i)$. -/
def compProdSum {r : ℕ} (seqs : Fin r → ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.univ : Finset (Fin r → Fin (n + 1))).filter
      (fun k => ∑ i, (k i).val = n), ∏ i, seqs i (k i).val

private lemma length_fibStepSeq (m n : ℕ) : (fibStepSeq m n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp [fibStepSeq, ih]

private lemma getD_fibStepSeq (m n k : ℕ) (hk : k ≤ n) :
    (fibStepSeq m n).getD k 0 = fibStep m k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    obtain h | rfl := lt_or_eq_of_le hk
    · cases n with
      | zero =>
        obtain rfl : k = 0 := by omega
        rfl
      | succ n =>
        rw [fibStepSeq, List.getD_append _ _ _ _ (by simpa [length_fibStepSeq] using h)]
        exact ih (by omega)
    · rfl

private lemma fibStep_add_two (m n : ℕ) :
    fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j) := by
  rw [fibStep, fibStepSeq, List.getD_append_right _ _ _ _ (by simp [length_fibStepSeq])]
  simp only [length_fibStepSeq, Nat.sub_self, List.getD_cons_zero]
  exact Finset.sum_congr rfl fun j hj =>
    getD_fibStepSeq m (n + 1) _ (by have := (Finset.mem_Icc.mp hj).1; omega)

open PowerSeries

private lemma coeff_shift (m j n : ℕ) :
    coeff n (X ^ j * fibStepGF m) = (fibStep m (n - j) : ℚ) := by
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · exact coeff_mk ..
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rfl

private lemma fibStepGF_denom (m : ℕ) :
    (1 - ∑ j ∈ Finset.Icc 1 m, X ^ j) * fibStepGF m = X := by
  ext n
  simp only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_shift, coeff_X]
  rw [fibStepGF, coeff_mk]
  have h0 : fibStep m 0 = 0 := rfl
  match n with
  | 0 => simp [h0]
  | 1 =>
    have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : (fibStep m (1 - j) : ℚ) = 0 := by
      simp [Nat.sub_eq_zero_of_le (Finset.mem_Icc.mp hj).1, h0]
    simp [Finset.sum_eq_zero hz, show fibStep m 1 = 1 from rfl]
  | n + 2 => simp [fibStep_add_two m n]

private lemma fibStepGF_sub_succ (m : ℕ) :
    fibStepGF m - fibStepGF (m + 1) =
      -(X ^ m) * fibStepGF m * fibStepGF (m + 1) := by
  have hm := fibStepGF_denom m
  have hs := fibStepGF_denom (m + 1)
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), pow_succ] at hs
  apply X_mul_cancel
  linear_combination fibStepGF (m + 1) * hm - fibStepGF m * hs

private lemma diff_single (t : ℕ) :
    fibStepGF (t + 1) - fibStepGF t = X ^ t * fibStepGF t * fibStepGF (t + 1) := by
  have h := fibStepGF_sub_succ t
  linear_combination -h

private lemma shift_succ (l m : ℕ) :
    (l + 1) * (m + (l + 1) - 1) = l * (m + l - 1) + (m + 2 * l) := by
  cases l with
  | zero => simp
  | succ l =>
    have e1 : m + (l + 1 + 1) - 1 = m + l + 1 := by omega
    have e2 : m + (l + 1) - 1 = m + l := by omega
    rw [e1, e2]
    ring

private lemma coeff_prod_mk_aux (r : ℕ) :
    ∀ (g : Fin r → ℕ → ℚ) (n N : ℕ), n ≤ N →
      coeff n (∏ j, PowerSeries.mk (g j)) =
        ∑ k ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
          (fun k => ∑ i, (k i).val = n), ∏ i, g i (k i).val := by
  induction r with
  | zero =>
    intro g n N hN
    have hU := Finset.univ_unique (α := Fin 0 → Fin (N + 1))
    rw [hU]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn' : ¬ (0 = n) := fun h => hn h.symm
      simp [hn, hn']
  | succ r ih =>
    intro g n N hN
    have hProd : (∏ j, PowerSeries.mk (g j)) =
        PowerSeries.mk (g 0) * ∏ j : Fin r, PowerSeries.mk (g j.succ) :=
      Fin.prod_univ_succ _
    rw [hProd]
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk]
    have hMid : ∀ (t : Fin (N + 1)) (s : Fin r → Fin (N + 1)),
        (if ∑ i, (((Fin.consEquiv (fun _ : Fin (r + 1) => Fin (N + 1))) (t, s)) i).val
            = n then
          ∏ i, g i ((((Fin.consEquiv (fun _ : Fin (r + 1) => Fin (N + 1))) (t, s))) i).val
          else (0 : ℚ)) =
        (if t.val + ∑ i, (s i).val = n then
          g 0 t.val * ∏ i : Fin r, g i.succ (s i).val else 0) := by
      intro t s
      rw [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero]
      have hS : (∑ i : Fin r, ((Fin.cons
            (α := fun _ : Fin (r + 1) => Fin (N + 1)) (t, s).1 (t, s).2 i.succ).val : ℕ)) =
          ∑ i : Fin r, (((t, s).2 i).val : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.cons_succ]
      have hP : (∏ i : Fin r, g i.succ ((Fin.cons
            (α := fun _ : Fin (r + 1) => Fin (N + 1)) (t, s).1 (t, s).2 i.succ).val : ℕ)) =
          ∏ i : Fin r, g i.succ (((t, s).2 i).val : ℕ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Fin.cons_succ]
      rw [hS, hP]
    have hInner : ∀ (t : Fin (N + 1)),
        (∑ s : Fin r → Fin (N + 1), (if t.val + ∑ i, (s i).val = n then
          g 0 t.val * ∏ i : Fin r, g i.succ (s i).val else (0 : ℚ))) =
        (if t.val ≤ n then g 0 t.val *
          (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
            (fun s => ∑ i, (s i).val = n - t.val),
            ∏ i : Fin r, g i.succ (s i).val) else 0) := by
      intro t
      by_cases ht : t.val ≤ n
      · rw [ite_eq_left ht, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : ∑ i, (s i).val = n - t.val
        · have hP : t.val + ∑ i, (s i).val = n := by omega
          rw [ite_eq_left hP, ite_eq_left hs]
        · have hP : ¬ (t.val + ∑ i, (s i).val = n) := by omega
          rw [ite_eq_right hP, ite_eq_right hs]
      · rw [ite_eq_right ht]
        apply Finset.sum_eq_zero
        intro s _
        have hP : ¬ (t.val + ∑ i, (s i).val = n) := by omega
        exact ite_eq_right hP
    have hRHS : (∑ k ∈ (Finset.univ : Finset (Fin (r + 1) → Fin (N + 1))).filter
          (fun k => ∑ i, (k i).val = n), ∏ i, g i (k i).val) =
        ∑ k ∈ Finset.range n.succ,
          g 0 k * (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
            (fun s => ∑ i, (s i).val = n - k), ∏ i : Fin r, g i.succ (s i).val) := by
      rw [Finset.sum_filter]
      have hRe := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin (N + 1)))
        (fun k => if ∑ i, (k i).val = n then ∏ i, g i (k i).val else (0 : ℚ))).symm
      rw [hRe, Fintype.sum_prod_type]
      simp only [hMid, hInner]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ n then g 0 k *
        (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
          (fun s => ∑ i, (s i).val = n - k), ∏ i : Fin r, g i.succ (s i).val) else 0)]
      have hSub : Finset.range n.succ ⊆ Finset.range (N + 1) :=
        Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
      have hVan : ∀ k ∈ Finset.range (N + 1), k ∉ Finset.range n.succ →
          (if k ≤ n then g 0 k * (∑ s ∈ (Finset.univ : Finset (Fin r → Fin (N + 1))).filter
            (fun s => ∑ i, (s i).val = n - k), ∏ i : Fin r, g i.succ (s i).val) else (0 : ℚ)) =
              0 := by
        intro k _ hk
        have hk' : ¬ k ≤ n := by
          rw [Finset.mem_range, not_lt] at hk
          omega
        rw [ite_eq_right hk']
      rw [(Finset.sum_subset hSub hVan).symm]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by
        have hkm := Finset.mem_range.mp hk
        omega
      rw [ite_eq_left hkn]
    rw [hRHS]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : n - k ≤ N := by
      have hkm := Finset.mem_range.mp hk
      omega
    congr 1
    exact ih (fun j t => g j.succ t) (n - k) N hle

private lemma prod_diff_eq (l m : ℕ) :
    ∏ j : Fin l, (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val)) =
      X ^ (l * (m + l - 1)) * ∏ j : Fin (2 * l), fibStepGF (m + j.val) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hLHS : (∏ j : Fin (l + 1),
          (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val))) =
        (∏ j : Fin l, (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val))) *
          (fibStepGF (m + 2 * l + 1) - fibStepGF (m + 2 * l)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
    have hRHS : (∏ j : Fin (2 * (l + 1)), fibStepGF (m + j.val)) =
        (∏ j : Fin (2 * l), fibStepGF (m + j.val)) *
          fibStepGF (m + 2 * l) * fibStepGF (m + 2 * l + 1) := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Fin.prod_univ_castSucc,
        Fin.prod_univ_castSucc]
      congr 1
    rw [hLHS, hRHS, ih, diff_single, shift_succ, pow_add]
    ring

private lemma cast_compProdSum_eq_coeff_prod {r : ℕ} (g : Fin r → ℕ → ℤ) (n : ℕ) :
    (compProdSum g n : ℚ) = coeff n (∏ j, PowerSeries.mk (fun k => (g j k : ℚ))) := by
  unfold compProdSum
  push_cast
  exact (coeff_prod_mk_aux r (fun j k => (g j k : ℚ)) n n le_rfl).symm

/-- **Composition-product sums as generating-function coefficients.** The sum over compositions
of `t` of the product of Fibonacci step numbers of orders `s` is the degree-`t` coefficient of
the product of their generating functions. -/
lemma cast_compProdSum_fibStep {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    ((compProdSum (fun j k => fibStep (s j) k) t : ℤ) : ℚ) =
      coeff t (∏ j : Fin r, fibStepGF (s j)) := by
  rw [cast_compProdSum_eq_coeff_prod]
  refine congrArg (coeff t) (Finset.prod_congr rfl ?_)
  intro j _
  ext k
  simpa only [coeff_mk, pow_zero, one_mul, Nat.sub_zero] using
    (coeff_X_pow_mul_fibStepGF (s j) 0 k).symm

/-- **Splitting off the first part of a composition.** The composition-product sum for a tuple
with head sequence `a` and tail `g` sums `a k` times the composition-product sum for `g` at
`n - k`, over `0 ≤ k ≤ n`. -/
lemma compProdSum_cons {r : ℕ} (a : ℕ → ℤ) (g : Fin r → ℕ → ℤ) (n : ℕ) :
    compProdSum (Fin.cons (α := fun _ => ℕ → ℤ) a g) n =
      ∑ k ∈ Finset.range (n + 1), a k * compProdSum g (n - k) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_eq_coeff_prod, Fin.prod_univ_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [cast_compProdSum_eq_coeff_prod, Fin.cons_zero, Fin.cons_succ, coeff_mk]

private lemma coeff_compProdSum_diff (l m t : ℕ) :
    ((compProdSum (fun (j : Fin l) k =>
      fibStep (m + 2 * j.val + 1) k - fibStep (m + 2 * j.val) k) t : ℤ) : ℚ) =
      coeff t (∏ j : Fin l,
        (fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val))) := by
  have h := coeff_prod_mk_aux l
    (fun j k => (((fibStep (m + 2 * j.val + 1) k - fibStep (m + 2 * j.val) k : ℤ)) : ℚ))
    t t le_rfl
  have hmk : ∀ j : Fin l, PowerSeries.mk
        (fun k => (((fibStep (m + 2 * j.val + 1) k - fibStep (m + 2 * j.val) k : ℤ)) : ℚ))
      = fibStepGF (m + 2 * j.val + 1) - fibStepGF (m + 2 * j.val) := by
    intro j
    ext k
    simp only [PowerSeries.coeff_mk, map_sub, fibStepGF]
    exact Int.cast_sub _ _
  simp only [hmk] at h
  unfold compProdSum at ⊢
  push_cast at h ⊢
  exact h.symm

-- Coefficient comparison gives the result without using the positivity hypotheses.
set_option linter.unusedVariables false in
/-- **Convolution of an even number of consecutive Fibonacci step sequences.** Write $F^{(s)}_k$
for the Fibonacci $s$-step numbers, and write $\sum_{K(r,N)}$ for a sum over all
$(k_1, \dots, k_r) \in \mathbb{N}^r$ with $k_1 + \dots + k_r = N$. For all natural numbers
$\ell \ge 1$, $m \ge 1$ and $n \ge \ell(m + \ell - 1)$,
$$
\sum_{K(2\ell, n - \ell(m + \ell - 1))} \prod_{j=0}^{2\ell-1} F^{(m+j)}_{k_{j+1}} =
\sum_{K(\ell, n)} \prod_{j=0}^{\ell-1} \left(F^{(m+2j+1)}_{k_{j+1}} - F^{(m+2j)}_{k_{j+1}}\right).
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 35. -/
theorem compProdSum_even (l m n : ℕ) (hl : 1 ≤ l)
    (hm : 1 ≤ m) (hn : l * (m + l - 1) ≤ n) :
    @compProdSum (2 * l) (fun (j : Fin (2 * l)) k =>
        fibStep (m + j.val) k) (n - l * (m + l - 1)) =
      @compProdSum l (fun (j : Fin l) k =>
        fibStep (m + 2 * j.val + 1) k - fibStep (m + 2 * j.val) k) n
    := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_compProdSum_fibStep, coeff_compProdSum_diff, prod_diff_eq]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, PowerSeries.coeff_X_pow_mul]

/-- **Nonvanishing of the Fibonacci step denominator.** For every natural number `m`,
`1 - ∑ j ∈ Finset.Icc 1 m, X ^ j` is nonzero as a rational power series. -/
lemma one_sub_sum_X_pow_ne_zero (m : ℕ) :
    (1 - ∑ j ∈ Finset.Icc 1 m, X ^ j : PowerSeries ℚ) ≠ 0 :=
  left_ne_zero_of_mul ((one_sub_sum_X_pow_mul_fibStepGF m).trans_ne (X_ne_zero (R := ℚ)))

-- Clear the four denominators, then compare the resulting polynomials in `X`.
private lemma fibStepGF_four :
    2 * (X ^ 9 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4 * fibStepGF 5)) =
      fibStepGF 5 - X * fibStepGF 5 + X ^ 2 * fibStepGF 5 +
        X * fibStepGF 3 + X ^ 3 * fibStepGF 3 - X ^ 4 * fibStepGF 2 -
        2 * (X * fibStepGF 4) - 2 * (X ^ 3 * fibStepGF 4) - X + X ^ 2 - X ^ 3 := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hD₀ (m : ℕ) : D m ≠ 0 := one_sub_sum_X_pow_ne_zero m
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hD₀ 2) (hD₀ 3)) (hD₀ 4)) (hD₀ 5))
  calc
    _ = 2 * X ^ 9 * ((D 2 * fibStepGF 2) * (D 3 * fibStepGF 3) *
        (D 4 * fibStepGF 4) * (D 5 * fibStepGF 5)) := by ring
    _ = (1 - X + X ^ 2) * D 2 * D 3 * D 4 * (D 5 * fibStepGF 5) +
        (X + X ^ 3) * D 2 * D 4 * D 5 * (D 3 * fibStepGF 3) -
        X ^ 4 * D 3 * D 4 * D 5 * (D 2 * fibStepGF 2) -
        2 * (X + X ^ 3) * D 2 * D 3 * D 5 * (D 4 * fibStepGF 4) +
        (-X + X ^ 2 - X ^ 3) * D 2 * D 3 * D 4 * D 5 := by
      simp only [hD]
      norm_num [D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Four-fold convolution of the Fibonacci, tribonacci, tetranacci and pentanacci numbers.**
Write $F_n$, $T_n$, $Q_n$ and $P_n$ for the Fibonacci $m$-step numbers $F^{(m)}_n$ with
$m = 2, 3, 4, 5$ respectively. For every integer $n \ge 5$,
$2 \sum F_{k_1} T_{k_2} Q_{k_3} P_{k_4} = P_{n+4} - P_{n+3} + P_{n+2} + T_{n+3} + T_{n+1} -
F_n - 2Q_{n+3} - 2Q_{n+1}$, where the sum runs over all $4$-tuples $(k_1, k_2, k_3, k_4)$ of
nonnegative integers with $k_1 + k_2 + k_3 + k_4 = n - 5$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 32. -/
theorem two_mul_compProdSum_four (n : ℕ) (hn : 5 ≤ n) :
    2 * compProdSum (fun i k => ![fibStep 2, fibStep 3,
        fibStep 4, fibStep 5] i k) (n - 5) =
      fibStep 5 (n + 4) - fibStep 5 (n + 3) + fibStep 5 (n + 2) +
        fibStep 3 (n + 3) + fibStep 3 (n + 1) - fibStep 2 n -
        2 * fibStep 4 (n + 3) - 2 * fibStep 4 (n + 1) := by
  have hn₉ : 9 ≤ n + 4 := by omega
  have h := congrArg (coeff (n + 4) (R := ℚ)) fibStepGF_four
  simp only [map_add, map_sub, coeff_ofNat_mul] at h
  rw [coeff_X_pow_mul', ite_eq_left hn₉] at h
  have hc₀ (m : ℕ) := coeff_X_pow_mul_fibStepGF m 0 (n + 4)
  have hc₁ (m : ℕ) := coeff_X_pow_mul_fibStepGF m 1 (n + 4)
  simp only [pow_zero, one_mul, Nat.sub_zero] at hc₀
  simp only [pow_one] at hc₁
  simp only [hc₀, hc₁, coeff_X_pow_mul_fibStepGF, coeff_X, coeff_X_pow,
    ite_eq_right (show n + 4 ≠ 1 by omega), ite_eq_right (show n + 4 ≠ 2 by omega),
    ite_eq_right (show n + 4 ≠ 3 by omega), sub_zero, add_zero] at h
  rw [show n + 4 - 9 = n - 5 by omega, show n + 4 - 1 = n + 3 by omega,
    show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega,
    Nat.add_sub_cancel] at h
  have hs : (fun i k => ![fibStep 2, fibStep 3, fibStep 4, fibStep 5] i k) =
      (fun (i : Fin 4) k => fibStep (![2, 3, 4, 5] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_four]
  exact h

private noncomputable def pellGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (MetaMathlibExt.pellNumber n : ℚ)

private lemma pellGF_denom : (1 - 2 * X - X ^ 2) * pellGF = X := by
  have h : (1 - 2 * X - X ^ 2) * pellGF = pellGF - 2 * (X * pellGF) - X ^ 2 * pellGF := by
    ring
  rw [h]
  ext n
  rcases n with _ | _ | n
  · simp [pellGF, MetaMathlibExt.pellNumber_initial]
  · norm_num [pellGF, MetaMathlibExt.pellNumber_initial, coeff_succ_X_mul, coeff_X_pow_mul']
  · simp [map_sub, coeff_succ_X_mul, coeff_X_pow_mul', pellGF,
      show 2 ≤ n + 1 + 1 by omega, show n + 1 + 1 - 2 = n by omega,
      MetaMathlibExt.pellNumber_succ_succ, coeff_X]

-- Shifting by three leaves only the degree-one correction in the closed form.
private lemma pellGF_mul_fibStepGF_two_three :
    2 * (X ^ 3 * (pellGF * (fibStepGF 2 * fibStepGF 3))) =
      X ^ 2 * pellGF - fibStepGF 3 - X * fibStepGF 3 + 2 * (X * fibStepGF 2) + X := by
  let Dp : PowerSeries ℚ := 1 - 2 * X - X ^ 2
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hp : Dp * pellGF = X := pellGF_denom
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have nonzero {d f : PowerSeries ℚ} (h : d * f = X) : d ≠ 0 := by
    intro hd
    exact (X_ne_zero (R := ℚ)) (by simpa [hd] using h.symm)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (nonzero hp) (nonzero (hD 2))) (nonzero (hD 3)))
  calc
    _ = 2 * X ^ 3 * ((Dp * pellGF) * (D 2 * fibStepGF 2) * (D 3 * fibStepGF 3)) := by ring
    _ = X ^ 2 * D 2 * D 3 * (Dp * pellGF) - (1 + X) * Dp * D 2 * (D 3 * fibStepGF 3) +
        2 * X * Dp * D 3 * (D 2 * fibStepGF 2) + X * Dp * D 2 * D 3 := by
      simp only [hp, hD]
      norm_num [Dp, D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Closed form for the Pell–Fibonacci–tribonacci triple convolution.** Write $\mathcal{P}_n$
for the Pell numbers, $F_n$ for the Fibonacci numbers and $T_n$ for the tribonacci numbers (the
Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 2$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum \mathcal{P}_{k_1} F_{k_2} T_{k_3} = \mathcal{P}_{n+1} - T_{n+3} - T_{n+2} + 2F_{n+2}$,
where the sum runs over all triples $(k_1, k_2, k_3)$ of nonnegative integers with
$k_1 + k_2 + k_3 = n$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 23. -/
theorem two_mul_compProdSum_pell_fib_trib (n : ℕ) :
    2 * compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep 2, fibStep 3] i k) n =
      (MetaMathlibExt.pellNumber (n + 1) : ℤ) - fibStep 3 (n + 3) -
        fibStep 3 (n + 2) + 2 * fibStep 2 (n + 2) := by
  have h := congrArg (coeff (n + 3) (R := ℚ)) pellGF_mul_fibStepGF_two_three
  have hc (m t : ℕ) : coeff t (fibStepGF m) = (fibStep m t : ℚ) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using coeff_X_pow_mul_fibStepGF m 0 t
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul', le_add_self, ↓reduceIte,
    Nat.add_sub_cancel, show n + 3 - 2 = n + 1 by omega, coeff_succ_X_mul, hc, pellGF,
    coeff_mk, coeff_X, show n + 3 ≠ 1 by omega, add_zero] at h
  have hs : (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ), fibStep 2, fibStep 3] i k) =
      Fin.cons (α := fun _ => ℕ → ℤ) (fun t => (MetaMathlibExt.pellNumber t : ℤ))
        (fun (i : Fin 2) k => fibStep (![2, 3] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs, compProdSum_cons]
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [cast_compProdSum_fibStep, Fin.prod_univ_two, show ![2, 3] (0 : Fin 2) = 2 from rfl,
    show ![2, 3] (1 : Fin 2) = 3 from rfl]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_mk] using h

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
