/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Ideal.Quotient.Basic


/-!
# OOZ-qMZVs and SZ-star duality

Defines SZ-star q-multiple zeta values and proves that an OOZ-qMZV of an index
that is empty or has positive first entry equals the SZ-star qMZV of its SZ dual.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (iii) (after Ebrahimi-Fard, Manchon and Singer).
-/

open PowerSeries Finset

namespace MetaMathlibExt

@[expose] public section


/-- **Partial sums of SZ-star qMZVs.** For an index $k = (k_1, \dots, k_r)$ of natural numbers and
a bound $M \in \mathbb{N}$, the partial sum is the formal power series in $q$ over $\mathbb{Q}$
$$
\sum_{M \ge m_1 \ge \dots \ge m_r > 0} \prod_{j=1}^{r} \frac{q^{m_j k_j}}{(1 - q^{m_j})^{k_j}};
$$
for the empty index it is $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (iii) (SZ-star qMZVs, defining sum truncated at `m₁ ≤ M`). -/
public noncomputable def szStarQMZVPartial : List ℕ → ℕ → ℚ⟦X⟧
  | [], _ => 1
  | k :: ks, M => ∑ m ∈ Finset.Icc 1 M, (X ^ m * (1 - X ^ m)⁻¹) ^ k * szStarQMZVPartial ks m

/-- **SZ-star qMZVs.** For an index $k = (k_1, \dots, k_r)$ of natural numbers, the SZ-star qMZV
$\zeta_q^{SZ,\star}(k)$ is the formal power series in $q$ over $\mathbb{Q}$
$$
\zeta_q^{SZ,\star}(k_1, \dots, k_r) =
\sum_{m_1 \ge \dots \ge m_r > 0} \prod_{j=1}^{r} \frac{q^{m_j k_j}}{(1 - q^{m_j})^{k_j}},
$$
with $\zeta_q^{SZ,\star}(\varnothing) = 1$. Precisely, its coefficient of $q^N$ is defined as the
coefficient of $q^N$ in the partial sum over $N \ge m_1 \ge \dots \ge m_r > 0$. For $k_1 \ge 1$ the
summands with $m_1 > N$ have $q$-adic order $> N$, so this is the coefficient of $q^N$ in the full
sum; for $k_1 = 0$ the full sum is not a formal power series and the value is a junk value.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (iii) (the map `ζ_q^{SZ,⋆}` of SZ-star qMZVs). -/
public noncomputable def szStarQMZV (k : List ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun N => coeff N (szStarQMZVPartial k N)

end

private def leftStep {R : Type*} [CommRing R] (A : ℕ → R) :
    Bool → (ℕ → R) → ℕ → R
  | true, f, m => A m * f m
  | false, f, m => ∑ j ∈ Ico 1 m, f j
private def rightStep {R : Type*} [CommRing R] (x : R) (A : ℕ → R) :
    Bool → (ℕ → R) → ℕ → R
  | true, f, m => x ^ m * A m * f m
  | false, f, m => ∑ j ∈ Ico 1 (m + 1), f j
private lemma geometric_segment {R : Type*} [CommRing R] (x : R) (A : ℕ → R)
    (N m n : ℕ) (hx : x ^ (N + 1) = 0) (hm : 0 < m) (hn : n ≤ N + 1)
    (hA : (1 - x ^ m) * A m = 1) :
    (∑ j ∈ Ico n (N + 1), x ^ (m * j)) = x ^ (m * n) * A m := by
  have hz : (x ^ m) ^ (N + 1) = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (Nat.le_mul_of_pos_left _ hm) hx
  simp only [pow_mul]
  calc
    (∑ j ∈ Ico n (N + 1), (x ^ m) ^ j) =
        (∑ j ∈ Ico n (N + 1), (x ^ m) ^ j) * ((1 - x ^ m) * A m) := by rw [hA, mul_one]
    _ = (x ^ m) ^ n * A m := by
      rw [← mul_assoc, geom_sum_Ico_mul_neg _ hn, hz, sub_zero]
private lemma steps_adjoint {R : Type*} [CommRing R] (x : R) (A : ℕ → R)
    (N : ℕ) (hx : x ^ (N + 1) = 0)
    (hA : ∀ m, 0 < m → (1 - x ^ m) * A m = 1)
    (b : Bool) (f g : ℕ → R) :
    (∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
      x ^ (m * n) * leftStep A b f m * g n) =
    ∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
      x ^ (m * n) * f m * rightStep x A (!b) g n := by
  cases b
  · simp only [leftStep, Bool.not_false, rightStep, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_Ico_Ico_comm']
    refine sum_congr rfl fun m hm => ?_
    simp_rw [Nat.mul_comm _ n]
    rw [← sum_mul, ← sum_mul,
      geometric_segment x A N n (m + 1) hx (mem_Ico.mp hn).1
        (Nat.succ_le_of_lt (mem_Ico.mp hm).2) (hA n (mem_Ico.mp hn).1)]
    simp only [Nat.mul_add, Nat.mul_one, pow_add]
    rw [Nat.mul_comm n m]
    ac_rfl
  · simp only [leftStep, Bool.not_true, rightStep, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [← sum_Ico_Ico_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_mul, ← sum_mul,
      geometric_segment x A N m n hx (mem_Ico.mp hm).1
        (Nat.le_of_lt (mem_Ico.mp hn).2) (hA m (mem_Ico.mp hm).1)]
    ac_rfl
private lemma words_adjoint {R : Type*} [CommRing R] (x : R) (A : ℕ → R)
    (N : ℕ) (hx : x ^ (N + 1) = 0)
    (hA : ∀ m, 0 < m → (1 - x ^ m) * A m = 1)
    (u : List Bool) (f g : ℕ → R) :
    (∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
      x ^ (m * n) * u.foldr (leftStep A) f m * g n) =
    ∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
      x ^ (m * n) * f m * (u.reverse.map not).foldr (rightStep x A) g n := by
  induction u generalizing g with
  | nil => rfl
  | cons b u ih =>
    simpa only [List.foldr_cons, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.foldr_append, List.foldr_nil] using
      (steps_adjoint x A N hx hA b (u.foldr (leftStep A) f) g).trans (ih _)

private lemma left_true_run {R : Type*} [CommRing R] (A : ℕ → R)
    (a : ℕ) (f : ℕ → R) (m : ℕ) :
    (List.replicate a true).foldr (leftStep A) f m = A m ^ a * f m := by
  induction a with
  | zero => simp
  | succ a ih => simp only [List.replicate_succ, List.foldr_cons, leftStep, ih,
      pow_succ, mul_assoc, mul_left_comm]
private lemma left_word_tail {R : Type*} [CommRing R] (φ : ℚ⟦X⟧ →+* R)
    (k : List ℕ) (M : ℕ) :
    (false :: szWord k).dropLast.foldr (leftStep (fun m => φ ((1 - X ^ m)⁻¹)))
      (fun _ => 1) M = φ (oozQMZVPartial k M) := by
  have hI (b : ℕ) : Ioo 0 b = Ico 1 b := by ext; simp; omega
  induction k generalizing M with
  | nil => simp [szWord, oozQMZVPartial]
  | cons a k ih =>
    simp only [szWord, List.map_cons, List.flatten_cons, List.append_assoc]
    change (([false] ++ List.replicate a true) ++ false :: szWord k).dropLast.foldr
      (leftStep (fun m => φ ((1 - X ^ m)⁻¹))) (fun _ => 1) M = _
    rw [List.dropLast_append_cons, List.foldr_append]
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, leftStep,
      left_true_run, ih, oozQMZVPartial, map_sum, map_mul, map_pow, hI]
private lemma decoded_star_partial {R : Type*} [CommRing R] (φ : ℚ⟦X⟧ →+* R)
    (c : ℕ) (u : List Bool) (M : ℕ) :
    φ (szStarQMZVPartial (szIndexOfWordAux c (u ++ [false])) M) =
      ∑ m ∈ Ico 1 (M + 1), (φ X ^ m * φ ((1 - X ^ m)⁻¹)) ^ c *
        u.foldr (rightStep (φ X) (fun m => φ ((1 - X ^ m)⁻¹))) (fun _ => 1) m := by
  have hI (b : ℕ) : Icc 1 b = Ico 1 (b + 1) := by ext; simp
  induction u generalizing c M with
  | nil => simp only [List.nil_append, szIndexOfWordAux, szStarQMZVPartial, hI,
      map_sum, map_mul, map_pow, mul_one, List.foldr_nil]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, szIndexOfWordAux, szStarQMZVPartial, hI, map_sum,
        map_mul, map_pow, ih, pow_zero, one_mul]
      rfl
    · simpa only [List.cons_append, szIndexOfWordAux, List.foldr_cons, rightStep,
        pow_succ, mul_assoc] using ih (c + 1) M

private lemma finite_duality {R : Type*} [CommRing R] (φ : ℚ⟦X⟧ →+* R)
    (b : ℕ) (ks : List ℕ) (N : ℕ) (hx : φ X ^ (N + 1) = 0) :
    φ (∑ m ∈ Ico 1 (N + 1), X ^ m * ((1 - X ^ m)⁻¹) ^ (b + 1) *
      oozQMZVPartial ks m) = φ (szStarQMZVPartial (szDualIndex ((b + 1) :: ks)) N) := by
  let A : ℕ → R := fun m => φ ((1 - X ^ m)⁻¹)
  have hA (m : ℕ) (hm : 0 < m) : (1 - φ X ^ m) * A m = 1 := by
    have h := congrArg φ (PowerSeries.mul_inv_cancel
      (1 - X ^ m : ℚ⟦X⟧) (by simp [hm.ne']))
    rw [map_mul, map_sub, map_one, map_pow] at h
    exact h
  let u := List.replicate b true ++ (false :: szWord ks).dropLast
  have he : (false :: szWord ks).dropLast ++ [false] = false :: szWord ks := by
    cases h : ks.reverse with
    | nil =>
      have hk : ks = [] := by simpa using congrArg List.reverse h
      simp [hk, szWord]
    | cons d ts =>
      have hk : ks = ts.reverse ++ [d] := by simpa using congrArg List.reverse h
      simp only [hk, szWord, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        ← List.cons_append, ← List.append_assoc, List.dropLast_concat]
  have hv : szWord ((b + 1) :: ks) = true :: (u ++ [false]) := by
    simp only [szWord, List.map_cons, List.flatten_cons, List.append_assoc,
      List.replicate_succ, List.cons_append]
    change true :: (List.replicate b true ++ false :: szWord ks) = _
    simp only [u, List.append_assoc, he]
  have hr : szDualIndex ((b + 1) :: ks) =
      szIndexOfWordAux 0 (true :: ((u.reverse.map not) ++ [false])) := by
    simp [szDualIndex, hv]
  have ho : φ (∑ m ∈ Ico 1 (N + 1), X ^ m * ((1 - X ^ m)⁻¹) ^ (b + 1) *
      oozQMZVPartial ks m) =
      ∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
        φ X ^ (m * n) * u.foldr (leftStep A) (fun _ => 1) m * 1 := by
    simp only [map_sum, map_mul, map_pow]
    refine sum_congr rfl fun m hm => ?_
    rw [← sum_mul, ← sum_mul,
      geometric_segment (φ X) A N m 1 hx (mem_Ico.mp hm).1 (by omega)
        (hA m (mem_Ico.mp hm).1)]
    simp only [mul_one, u, List.foldr_append, left_true_run, pow_succ]
    simp only [A, left_word_tail]
    change φ X ^ m * (A m ^ b * A m) * φ (oozQMZVPartial ks m) =
      φ X ^ m * A m * (A m ^ b * φ (oozQMZVPartial ks m))
    ac_rfl
  have hs : φ (szStarQMZVPartial (szDualIndex ((b + 1) :: ks)) N) =
      ∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1), φ X ^ (m * n) * 1 *
        (u.reverse.map not).foldr (rightStep (φ X) A) (fun _ => 1) n := by
    rw [hr, szIndexOfWordAux, decoded_star_partial]
    simp only [zero_add, pow_one, mul_one]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    simp_rw [Nat.mul_comm _ n]
    rw [← sum_mul,
      geometric_segment (φ X) A N n 1 hx (mem_Ico.mp hn).1 (by omega)
        (hA n (mem_Ico.mp hn).1)]
    simp only [Nat.mul_one]
    rfl
  rw [ho, hs]
  exact words_adjoint (φ X) A N hx hA u (fun _ => 1) (fun _ => 1)

/-- **OOZ-qMZVs are SZ-star qMZVs of the dual index.** For every index $k = (k_1, \dots, k_r)$ of
natural numbers that is empty or has $k_1 \ge 1$, the Ohno–Okuda–Zudilin qMZV of $k$ equals the
SZ-star qMZV of the SZ dual index $k^\dagger$: $\zeta_q^{OOZ}(k) = \zeta_q^{SZ,\star}(k^\dagger)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (iii) (after Ebrahimi-Fard, Manchon and Singer) (`integers-2024-A6-thm-17`). -/
public theorem oozQMZV_eq_szStarQMZV_szDualIndex (k : List ℕ)
    (hk₁ : ∀ a ∈ k.head?, 1 ≤ a) :
    oozQMZV k = szStarQMZV (szDualIndex k) := by
  cases k with
  | nil =>
    ext N
    simp [oozQMZV_nil, szStarQMZV, szStarQMZVPartial, szDualIndex, szWord, szIndexOfWordAux]
  | cons a ks =>
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
      have ha := hk₁ a (by simp)
      exact ⟨a - 1, by omega⟩
    ext N
    rw [coeff_oozQMZV_cons, szStarQMZV, coeff_mk]
    let φ := Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ (N + 1)})
    have hx : φ X ^ (N + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hI : Ioo 0 (N + 1) = Ico 1 (N + 1) := by ext; simp; omega
    have h := finite_duality φ b ks N hx
    rw [← hI, ← sub_eq_zero, ← map_sub] at h
    have hd : X ^ (N + 1) ∣ _ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact X_pow_dvd_iff.mp hd N (Nat.lt_succ_self N))

end MetaMathlibExt
