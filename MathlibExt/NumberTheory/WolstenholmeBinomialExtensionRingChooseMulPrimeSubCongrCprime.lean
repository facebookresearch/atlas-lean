/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.AlternatingChooseSums
import MathlibExt.NumberTheory.WolstenholmeBinomialCongruence


/-!
# Symmetrized binomial congruence for prime multiples

The finite-difference correction is expressed using symmetrized falling-factorial
coefficients. For prime `p`, natural `m, k` with `m + 1 < p`, and integer `n`, the
remainder is zero, or `Ring.choose n (m + 1) ≠ 0` and the remainder satisfies the
valuation bound of Kehila's Theorem 4; in particular it vanishes when
`Ring.choose n (m + 1) = 0`.

## References

* Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial Coefficients*,
  INTEGERS 26 (2026), Article A32, Theorem 4 (`integers-2026-A32-thm-4`).
-/

namespace MetaMathlibExt

open Polynomial Finset

private lemma alternating_weight_int (m j : ℕ) (n : ℤ) (hj : j ≤ m) :
    ∑ s ∈ Icc j m, (-1 : ℚ) ^ (s - j) * Ring.choose (n : ℚ) s * Ring.choose (s : ℚ) j =
      Ring.choose (n : ℚ) j * Ring.choose ((m : ℚ) - n) (m - j) := by
  let P : ℚ[X] := ∑ s ∈ Icc j m,
    (-1) ^ (s - j) * Ring.choose X s * Ring.choose (s : ℚ[X]) j
  let Q : ℚ[X] := Ring.choose X j * Ring.choose ((m : ℚ[X]) - X) (m - j)
  have hx (x : ℚ) : evalRingHom x X = x := by simp [evalRingHom]
  have h : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro x ⟨a, rfl⟩
    have ha := (alternating_choose_sum_identities m a 0).1 j hj
    have hh := ha.1.trans ha.2
    have hh' := congrArg (Int.castRingHom ℚ) hh
    simpa only [Set.mem_ofPred_eq, P, Q, ← coe_evalRingHom, map_sum, map_mul, map_pow,
      map_neg, map_one, Ring.map_choose, hx, map_sub, map_natCast, map_intCast] using hh'
  have hh := congrArg (evalRingHom (n : ℚ)) h
  simpa only [P, Q, map_sum, map_mul, map_pow, map_neg, map_one, Ring.map_choose,
    hx, map_sub, map_natCast] using hh
private lemma difference_sum_reorder (m : ℕ) (n : ℤ) (c : ℕ → ℚ) :
    ∑ l ∈ range (m + 1), Ring.choose (n : ℚ) l *
        ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * c j =
      ∑ j ∈ range (m + 1),
        Ring.choose (n : ℚ) j * Ring.choose ((m : ℚ) - n) (m - j) * c j := by
  simp_rw [mul_sum]
  have ht := sum_Ico_Ico_comm 0 (m + 1)
    (fun j l => Ring.choose (n : ℚ) l * ((-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * c j))
  simp only [Nat.Ico_zero_eq_range] at ht
  rw [← ht]
  apply sum_congr rfl
  intro j hj
  have hI : Ico j (m + 1) = Icc j m := Ico_succ_right_eq_Icc ..
  rw [hI]
  calc
    _ = (∑ l ∈ Icc j m, (-1 : ℚ) ^ (l - j) *
        Ring.choose (n : ℚ) l * Ring.choose (l : ℚ) j) * c j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      rw [Ring.choose_natCast]
      ring
    _ = _ := by rw [alternating_weight_int m j n (by simpa using mem_range.mp hj)]
private lemma endpoint_sums_int (m k : ℕ) (n : ℤ) :
    (∑ j ∈ range (m + 1), Ring.choose (n : ℚ) j *
        Ring.choose ((m : ℚ) - n) (m - j) * Ring.choose ((n : ℚ) - j) k =
      Ring.choose (n : ℚ) k * Ring.choose ((m : ℚ) - k) m) ∧
    (∑ j ∈ range (m + 1), Ring.choose (n : ℚ) j *
        Ring.choose ((m : ℚ) - n) (m - j) *
        (if j ≤ k then Ring.choose ((n : ℚ) - j) (k - j) else 0) =
      Ring.choose (n : ℚ) k * Ring.choose ((k : ℚ) + m - n) m) := by
  have hx (x : ℚ) : evalRingHom x X = x := by simp [evalRingHom]
  have extend (P Q : ℚ[X])
      (h : ∀ a : ℕ, evalRingHom (a : ℚ) P = evalRingHom (a : ℚ) Q) : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro x ⟨a, rfl⟩
    exact h a
  let P : ℚ[X] := ∑ j ∈ range (m + 1), Ring.choose X j *
    Ring.choose ((m : ℚ[X]) - X) (m - j) * Ring.choose ((X : ℚ[X]) - (j : ℚ[X])) k
  let Q : ℚ[X] := Ring.choose X k * Ring.choose ((m : ℚ[X]) - (k : ℚ[X])) m
  let U : ℚ[X] := ∑ j ∈ range (m + 1), Ring.choose X j *
    Ring.choose ((m : ℚ[X]) - X) (m - j) *
    (if j ≤ k then Ring.choose ((X : ℚ[X]) - (j : ℚ[X])) (k - j) else 0)
  let V : ℚ[X] := Ring.choose X k * Ring.choose ((k : ℚ[X]) + (m : ℚ[X]) - X) m
  have hP : P = Q := by
    apply extend
    intro a
    have ha := alternating_choose_sum_identities m a k
    have hh : ∑ j ∈ range (m + 1), Ring.choose (a : ℤ) j *
        Ring.choose ((m : ℤ) - a) (m - j) * Ring.choose ((a : ℤ) - j) k =
        Ring.choose (a : ℤ) k * Ring.choose ((m : ℤ) - k) m := by
      rw [← ha.2.1]
      apply sum_congr rfl
      intro j hj
      rw [← (ha.1 j (by simpa using mem_range.mp hj)).2]
    have hh' := congrArg (Int.castRingHom ℚ) hh
    simpa only [P, Q, map_sum, map_mul, map_pow, map_neg, map_one, Ring.map_choose,
      hx, map_sub, map_natCast, map_intCast] using hh'
  have hU : U = V := by
    apply extend
    intro a
    have ha := alternating_choose_sum_identities m a k
    have hh : ∑ j ∈ range (m + 1), Ring.choose (a : ℤ) j *
        Ring.choose ((m : ℤ) - a) (m - j) *
        (if j ≤ k then Ring.choose ((a : ℤ) - j) (k - j) else 0) =
        Ring.choose (a : ℤ) k * Ring.choose ((k : ℤ) + m - a) m := by
      rw [← ha.2.2]
      apply sum_congr rfl
      intro j hj
      rw [← (ha.1 j (by simpa using mem_range.mp hj)).2]
    have hh' := congrArg (Int.castRingHom ℚ) hh
    simpa only [U, V, map_sum, map_mul, map_pow, map_neg, map_one, Ring.map_choose,
      hx, map_sub, map_add, map_natCast, map_intCast, map_zero, apply_ite] using hh'
  constructor
  · have hh := congrArg (evalRingHom (n : ℚ)) hP
    simpa only [P, Q, map_sum, map_mul, Ring.map_choose, hx, map_sub, map_natCast] using hh
  · have hh := congrArg (evalRingHom (n : ℚ)) hU
    simpa only [U, V, map_sum, map_mul, Ring.map_choose, hx, map_sub, map_add,
      map_natCast, map_zero, apply_ite] using hh
private lemma interior_coefficient (j k i : ℕ) (n : ℤ) (hij : i ≤ j) :
    Ring.choose (n : ℚ) j * (if i ≤ k then Ring.choose ((n : ℚ) - j) (k - i) else 0) =
      ((∏ t ∈ range (j - i), ((n : ℚ) - k - t)) *
        (∏ t ∈ range i, ((k : ℚ) - t)) / j.factorial) * Ring.choose (n : ℚ) k := by
  have ff (x : ℚ) (r : ℕ) :
      (∏ t ∈ range r, (x - t)) = (r.factorial : ℚ) * Ring.choose x r := by
    rw [← descPochhammer_eval_eq_prod_range,
      ← descPochhammer_map (Int.castRingHom ℚ), eval_map]
    change (aeval x) (descPochhammer ℤ r) = _
    rw [aeval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  rw [ff, ff]
  by_cases hik : i ≤ k
  · rw [ite_eq_left hik]
    let N := j + k - i
    have hjN : j ≤ N := by dsimp [N]; omega
    have hkN : k ≤ N := by dsimp [N]; omega
    have hNj : N - j = k - i := by dsimp [N]; omega
    have hNk : N - k = j - i := by dsimp [N]; omega
    have hjfac : (N.choose j : ℚ) * j.factorial * (k - i).factorial = N.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hjN
      rw [hNj] at h
      exact_mod_cast h
    have hkfac : (N.choose k : ℚ) * k.factorial * (j - i).factorial = N.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hkN
      rw [hNk] at h
      exact_mod_cast h
    have hifac : (k.choose i : ℚ) * i.factorial * (k - i).factorial = k.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have he : (j.factorial : ℚ) * (N.choose j : ℚ) =
        (j - i).factorial * i.factorial * (k.choose i : ℚ) * (N.choose k : ℚ) := by
      apply mul_right_cancel₀ (show ((k - i).factorial : ℚ) ≠ 0 by
        exact_mod_cast Nat.factorial_ne_zero _)
      calc
        _ = (N.factorial : ℚ) := by simpa [mul_comm, mul_left_comm] using hjfac
        _ = (N.choose k : ℚ) * k.factorial * (j - i).factorial := hkfac.symm
        _ = _ := by rw [← hifac]; ring
    have hA := Ring.choose_smul_choose (n : ℚ) hjN
    have hB := Ring.choose_smul_choose (n : ℚ) hkN
    simp only [nsmul_eq_mul, hNj, hNk] at hA hB
    rw [Ring.choose_natCast, ← hA, ← mul_assoc]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (show (j.factorial : ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _)).2
    calc
      _ = ((j.factorial : ℚ) * (N.choose j : ℚ)) * Ring.choose (n : ℚ) N := by ring
      _ = _ := by
        rw [he]
        linear_combination (j - i).factorial * i.factorial * (k.choose i : ℚ) * hB
  · simp [hik, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : k < i)]
private lemma pair_interior (j : ℕ) (hj : 2 ≤ j) (f : ℕ → ℚ) :
    ∑ i ∈ Icc 1 (j - 1), f i =
      ∑ i ∈ Icc 1 (j / 2), (if j = 2 * i then (1 / 2 : ℚ) else 1) * (f i + f (j - i)) := by
  let h := j / 2
  have hsplit := sum_Ico_consecutive f (m := 1) (n := h + 1) (k := j)
    (by omega) (by dsimp [h]; omega)
  have hreflect : ∑ i ∈ Ico 1 (j - h), f (j - i) = ∑ i ∈ Ico (h + 1) j, f i := by
    apply sum_bij (fun i _ => j - i)
    · intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    · intro i hi i' hi' he
      simp only [mem_Ico] at hi hi'
      omega
    · intro i hi
      refine ⟨j - i, ?_, ?_⟩
      · simp only [mem_Ico] at hi ⊢
        omega
      · simp only [mem_Ico] at hi
        omega
    · intro i hi
      rfl
  have hI : Icc 1 (j - 1) = Ico 1 j := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  change _ = ∑ i ∈ Icc 1 h, _
  have hH : Icc 1 h = Ico 1 (h + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hI, hH, ← hsplit, ← hreflect]
  by_cases he : j = 2 * h
  · have hh : 1 ≤ h := by omega
    have hsub : j - h = h := by omega
    rw [hsub, sum_Ico_succ_top hh]
    rw [sum_Ico_succ_top hh]
    have hi : ∀ i ∈ Ico 1 h, j ≠ 2 * i := by
      intro i hi
      simp only [mem_Ico] at hi
      omega
    have hs : ∑ i ∈ Ico 1 h, (if j = 2 * i then (1 / 2 : ℚ) else 1) * (f i + f (j - i)) =
        ∑ i ∈ Ico 1 h, (f i + f (j - i)) := by
      apply sum_congr rfl
      intro i hi'
      rw [ite_eq_right (hi i hi'), one_mul]
    rw [hs, sum_add_distrib, ite_eq_left he, hsub]
    ring
  · have ho : j = 2 * h + 1 := by dsimp [h] at he ⊢; omega
    have hsub : j - h = h + 1 := by omega
    rw [hsub]
    have hs : ∑ i ∈ Ico 1 (h + 1), (if j = 2 * i then (1 / 2 : ℚ) else 1) * (f i + f (j - i)) =
        ∑ i ∈ Ico 1 (h + 1), (f i + f (j - i)) := by
      apply sum_congr rfl
      intro i hi
      rw [ite_eq_right (by omega), one_mul]
    rw [hs, sum_add_distrib]
private lemma correction_identity (p m k : ℕ) (n : ℤ) :
    let C : ℚ → ℕ → ℚ := Ring.choose
    let ff : ℚ → ℕ → ℚ := fun x i => ∏ t ∈ range i, (x - t)
    let c : ℕ → ℚ := fun j => ∑ i ∈ range (j + 1),
      if i ≤ k then C (j * p) (i * p) * C ((n : ℚ) - j) (k - i) else 0
    let d : ℕ → ℚ := fun l => C n l *
      ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * c j
    ∑ l ∈ Icc 1 m, d l =
      (C ((m : ℚ) - k) m + C ((k : ℚ) + m - n) m +
        (-1) ^ (m + 1) * C ((n : ℚ) - 1) m - 1) * C n k +
      ∑ j ∈ Icc 2 m, ∑ i ∈ Icc 1 (j / 2),
        (if j = 2 * i then (1 / 2 : ℚ) else 1) *
          ((ff ((n : ℚ) - k) (j - i) * ff k i +
            ff ((n : ℚ) - k) i * ff k (j - i)) / j.factorial *
            C ((m : ℚ) - n) (m - j) * C n k) * C (j * p) (i * p) := by
  intro C ff c d
  let B (j i : ℕ) : ℚ := Ring.choose ((j * p : ℕ) : ℚ) (i * p)
  let G (j i : ℕ) : ℚ := Ring.choose (n : ℚ) j *
    (if i ≤ k then Ring.choose ((n : ℚ) - j) (k - i) else 0) * B j i
  let W (j : ℕ) : ℚ := Ring.choose ((m : ℚ) - n) (m - j)
  have hG (j : ℕ) : Ring.choose (n : ℚ) j * c j = ∑ i ∈ range (j + 1), G j i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    dsimp only [c, C, G, B]
    simp only [Nat.cast_mul]
    split_ifs <;> ring
  have hinner (j : ℕ) : ∑ i ∈ range (j + 1), G j i =
      G j 0 + G j j - (if j = 0 then G 0 0 else 0) + ∑ i ∈ Icc 1 (j - 1), G j i := by
    by_cases hj : j = 0
    · simp [hj]
    · have hsplit := sum_range_add_sum_Ico (G j) (m := 1) (n := j) (by omega)
      have hI : Ico 1 j = Icc 1 (j - 1) := by
        ext i
        simp only [mem_Ico, mem_Icc]
        omega
      simp only [sum_range_one, hI] at hsplit
      rw [sum_range_succ, ← hsplit, ite_eq_right hj]
      ring
  have h0 (j : ℕ) : G j 0 = Ring.choose (n : ℚ) j * Ring.choose ((n : ℚ) - j) k := by
    simp [G, B]
  have htop (j : ℕ) : G j j = Ring.choose (n : ℚ) j *
      (if j ≤ k then Ring.choose ((n : ℚ) - j) (k - j) else 0) := by
    dsimp only [G, B]
    rw [Ring.choose_natCast]
    simp
  have hz : -W 0 = (-1 : ℚ) ^ (m + 1) * Ring.choose ((n : ℚ) - 1) m := by
    dsimp only [W]
    rw [Nat.sub_zero, show (m : ℚ) - n = -((n : ℚ) - m) by ring,
      Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast]
    push_cast
    rw [sub_add_cancel, pow_succ]
    ring
  have htotal : ∑ l ∈ range (m + 1), d l =
      (Ring.choose ((m : ℚ) - k) m + Ring.choose ((k : ℚ) + m - n) m) * Ring.choose (n : ℚ) k -
        W 0 * Ring.choose (n : ℚ) k +
        ∑ j ∈ range (m + 1), W j * ∑ i ∈ Icc 1 (j - 1), G j i := by
    rw [difference_sum_reorder m n c]
    change ∑ j ∈ range (m + 1), Ring.choose (n : ℚ) j * W j * c j = _
    have hterm (j : ℕ) : Ring.choose (n : ℚ) j * W j * c j =
        W j * ∑ i ∈ range (j + 1), G j i := by rw [← hG]; ring
    simp_rw [hterm, hinner, mul_add, mul_sub]
    simp_rw [mul_add]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib]
    have hsingle : ∑ j ∈ range (m + 1), W j * (if j = 0 then G 0 0 else 0) =
        W 0 * Ring.choose (n : ℚ) k := by
      simp [mul_ite, h0]
    rw [hsingle]
    have he := endpoint_sums_int m k n
    have he0 : ∑ j ∈ range (m + 1), W j * G j 0 =
        Ring.choose (n : ℚ) k * Ring.choose ((m : ℚ) - k) m := by
      simpa only [W, h0, mul_assoc, mul_left_comm, mul_comm] using he.1
    have het : ∑ j ∈ range (m + 1), W j * G j j =
        Ring.choose (n : ℚ) k * Ring.choose ((k : ℚ) + m - n) m := by
      simpa only [W, htop, mul_assoc, mul_left_comm, mul_comm] using he.2
    rw [he0, het]
    ring
  have hsmall := sum_range_add_sum_Ico d (m := 1) (n := m + 1) (by omega)
  have hd0 : d 0 = Ring.choose (n : ℚ) k := by
    simp [d, c, C]
  simp only [sum_range_one, hd0] at hsmall
  rw [show Ico 1 (m + 1) = Icc 1 m from Ico_succ_right_eq_Icc ..] at hsmall
  have hrestrict : ∑ j ∈ range (m + 1), W j * ∑ i ∈ Icc 1 (j - 1), G j i =
      ∑ j ∈ Icc 2 m, W j * ∑ i ∈ Icc 1 (j - 1), G j i := by
    symm
    apply sum_subset
    · intro j hj
      simp only [mem_Icc, mem_range] at hj ⊢
      omega
    · intro j hj hj'
      have h : j ≤ 1 := by
        simp only [mem_Icc, mem_range] at hj hj'
        omega
      rw [Icc_eq_empty_of_lt (by omega), sum_empty, mul_zero]
  rw [hrestrict] at htotal
  have hmiddle : ∑ j ∈ Icc 2 m, W j * ∑ i ∈ Icc 1 (j - 1), G j i =
      ∑ j ∈ Icc 2 m, ∑ i ∈ Icc 1 (j / 2),
        (if j = 2 * i then (1 / 2 : ℚ) else 1) *
          ((ff ((n : ℚ) - k) (j - i) * ff k i +
            ff ((n : ℚ) - k) i * ff k (j - i)) / j.factorial *
            C ((m : ℚ) - n) (m - j) * C n k) * C (j * p) (i * p) := by
    apply sum_congr rfl
    intro j hj
    rw [pair_interior j (mem_Icc.mp hj).1, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hij : i ≤ j := by have h := mem_Icc.mp hi; omega
    have hB : B j (j - i) = B j i := by
      dsimp [B]
      rw [Ring.choose_natCast, Ring.choose_natCast, Nat.sub_mul,
        Nat.choose_symm (Nat.mul_le_mul_right p hij)]
    dsimp only [G]
    rw [interior_coefficient j k i n hij, interior_coefficient j k (j - i) n (by omega),
      Nat.sub_sub_self hij, hB]
    dsimp only [W, C, ff, B]
    simp only [Nat.cast_mul]
    ring
  rw [hmiddle] at htotal
  change _ = _
  rw [← hz]
  linear_combination htotal + hsmall

/-- **The congruence for $\binom{np}{kp}$ with symmetrized coefficients.** Let $p$ be a prime,
let $m$ and $k$ be natural numbers with $m + 1 < p$, and let $n$ be an integer. For an integer
$x$ and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, for a rational
number $x$ write $(x)_r = x(x-1)\cdots(x-r+1)$ for the falling factorial, and let $v_p$ be the
$p$-adic valuation on $\mathbb{Q}$. Put
$$
C'_{00} = \left(\binom{m-k}{m} + \binom{k+m-n}{m} + (-1)^{m+1} \binom{n-1}{m} - 1\right)
\binom{n}{k}
$$
and, for $2 \le j \le m$ and $1 \le i \le \lfloor j/2 \rfloor$,
$$
C'_{ji} = \varepsilon_{ji} \, \frac{(n-k)_{j-i} \, (k)_i + (n-k)_i \, (k)_{j-i}}{j!}
\binom{m-n}{m-j} \binom{n}{k},
$$
where $\varepsilon_{ji} = 1/2$ if $j = 2i$ and $\varepsilon_{ji} = 1$ otherwise. Let
$$
X = \binom{np}{kp} - \binom{n}{k} - C'_{00} -
\sum_{j=2}^{m} \sum_{i=1}^{\lfloor j/2 \rfloor} C'_{ji} \binom{jp}{ip}.
$$
Then either $X = 0$, or $\binom{n}{m+1} \ne 0$ and
$v_p(X) \ge m + 1 + v_p\big(\binom{n}{m+1}\big)$. That is, $\binom{np}{kp} - \binom{n}{k}$ is
congruent to $C'_{00} + \sum_{j, i} C'_{ji} \binom{jp}{ip}$ modulo
$p^{m+1+v_p(\binom{n}{m+1})}$, and equal to it when $\binom{n}{m+1} = 0$.

The paper allows $n \in \mathbb{Z}_p$; only integers $n$ are covered here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 4
(`integers-2026-A32-thm-4`). -/
public theorem ringChoose_mul_prime_sub_congr_cprime (p m k : ℕ) (n : ℤ) (hp : p.Prime)
    (hmp : m + 1 < p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let ff : ℚ → ℕ → ℚ := fun x i => ∏ t ∈ Finset.range i, (x - t)
    let C00 : ℚ :=
      (C ((m : ℤ) - k) m + C ((k : ℤ) + m - n) m + (-1) ^ (m + 1) * C (n - 1) m - 1) * C n k
    let Cp : ℕ → ℕ → ℚ := fun j i =>
      (if j = 2 * i then (1 / 2 : ℚ) else 1) *
        ((ff ((n : ℚ) - k) (j - i) * ff k i + ff ((n : ℚ) - k) i * ff k (j - i)) / j.factorial *
          C ((m : ℤ) - n) (m - j) * C n k)
    let X : ℚ := C (n * p) (k * p) - C n k -
      (C00 + ∑ j ∈ Finset.Icc 2 m, ∑ i ∈ Finset.Icc 1 (j / 2), Cp j i * C ((j * p : ℕ) : ℤ) (i * p))
    X = 0 ∨ (C n (m + 1) ≠ 0 ∧
      ((m + 1 : ℕ) : ℤ) + padicValRat p (C n (m + 1)) ≤ padicValRat p X)
    := by
  intro C ff C00 Cp X
  have h := ringChoose_mul_prime_sub_congr_sum_d p m k n hp hmp
  have hmap (x : ℤ) (r : ℕ) :
      ((Ring.choose x r : ℤ) : ℚ) = Ring.choose (x : ℚ) r := by
    exact Ring.map_choose (Int.castRingHom ℚ) x r
  have hid := correction_identity p m k n
  dsimp only at h hid
  simp only [hmap] at h
  dsimp only [X, C00, Cp, C, ff]
  simp only [hmap, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Nat.cast_mul]
  rw [← hid]
  simpa only [Nat.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using h

end MetaMathlibExt
