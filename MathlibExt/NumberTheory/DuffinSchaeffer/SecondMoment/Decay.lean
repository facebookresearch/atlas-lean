/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Defs
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The decay lemma

This file proves `decayStatement : DecayStatement`, a form of Lemma 3.2 of M. Hauke-Treuer,
S. Vazquez and A. Walker (*Proving the Duffin–Schaeffer conjecture without GCD graphs*,
arXiv:2404.15123v2) for $q = 4$.

Write $U(i, j) = \lambda^{|i-j|}(a_i b_j e^{\mathbf{1}_{i \ne j}})^{3/4}$, so that
$m \le c_1 U \le U$. By AM-GM, $(a_i b_j)^{3/4} \le (a_i^{3/2} + b_j^{3/2})/2$, and the row and
column sums of $\lambda^{|i-j|}$ over $|i - j| \ge c$ are at most $2\lambda^c/(1-\lambda)$.
This bounds $\sum U$ by $1 + 2e\lambda/(1-\lambda)$, which gives the first claim. For the
second, let $k$ maximise $a_k b_k$ and put $\eta = (1 - a_k) + (1 - b_k)$.

1. The diagonal of $U$ is at most $(a_k b_k)^{1/4}$, so $1 - a_k b_k = O(\lambda)$ and
   $\eta = O(\lambda)$.
2. With $r = \eta^{1/4}$, the mass of $U$ off $(k, k)$ is $O(r^6 + \lambda r^3)$ while
   $U(k, k) \le 1 - \frac38 \eta$; as $\sum U \ge 1$ and $\eta$ is small, $r \le 128\lambda$.
3. The mass of $U$ on $|i - k| + |j - k| \ge 2$ is
   $O(r^6 + \lambda^2 r^3) = O(\lambda^6 + \lambda^5)$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

/-! ### Geometric row sums -/

/-- A finite sum of powers `lam ^ t` over exponents `t ≥ c` is at most `lam ^ c / (1 - lam)`. -/
private lemma sum_pow_le_of_forall_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) {c : ℕ}
    (T : Finset ℕ) (hT : ∀ t ∈ T, c ≤ t) : ∑ t ∈ T, lam ^ t ≤ lam ^ c / (1 - lam) := by
  calc ∑ t ∈ T, lam ^ t ≤ ∑ t ∈ Ico c (T.sup id + 1), lam ^ t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
        rw [Finset.mem_Ico]
        exact ⟨hT t ht, Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)⟩
    _ ≤ lam ^ c / (1 - lam) := geom_sum_Ico_le_of_lt_one h0 h1

/-- The kernel `lam ^ |i - j|`, restricted to `|i - j| ≥ c`. -/
private noncomputable def kern (lam : ℝ) (c i j : ℕ) : ℝ :=
  if c ≤ i - j + (j - i) then lam ^ (i - j + (j - i)) else 0

private lemma kern_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (c i j : ℕ) : 0 ≤ kern lam c i j := by
  unfold kern; split_ifs <;> positivity

/-- Row sums of the kernel: `∑_j lam ^ |i - j| [|i - j| ≥ c] ≤ 2 lam ^ c / (1 - lam)`. -/
private lemma row_sum_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (c i n : ℕ) :
    ∑ j ∈ range n, kern lam c i j ≤ 2 * lam ^ c / (1 - lam) := by
  have hL : ∑ j ∈ range n, (if j ≤ i ∧ c ≤ i - j then lam ^ (i - j) else 0) ≤
      lam ^ c / (1 - lam) := by
    rw [← Finset.sum_filter, ← Finset.sum_image (g := fun j => i - j) (f := fun t => lam ^ t)]
    · apply sum_pow_le_of_forall_le h0 h1
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      exact (Finset.mem_filter.1 hj).2.2
    · intro x hx y hy hxy
      have := (Finset.mem_filter.1 hx).2.1
      have := (Finset.mem_filter.1 hy).2.1
      simp only at hxy
      omega
  have hR : ∑ j ∈ range n, (if i < j ∧ c ≤ j - i then lam ^ (j - i) else 0) ≤
      lam ^ c / (1 - lam) := by
    rw [← Finset.sum_filter, ← Finset.sum_image (g := fun j => j - i) (f := fun t => lam ^ t)]
    · apply sum_pow_le_of_forall_le h0 h1
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      exact (Finset.mem_filter.1 hj).2.2
    · intro x hx y hy hxy
      have := (Finset.mem_filter.1 hx).2.1
      have := (Finset.mem_filter.1 hy).2.1
      simp only at hxy
      omega
  calc ∑ j ∈ range n, kern lam c i j
      ≤ ∑ j ∈ range n, ((if j ≤ i ∧ c ≤ i - j then lam ^ (i - j) else 0) +
          (if i < j ∧ c ≤ j - i then lam ^ (j - i) else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        unfold kern
        by_cases hji : j ≤ i
        · have e1 : j - i = 0 := by omega
          have hn : ¬ (i < j ∧ c ≤ j - i) := by omega
          have hiff : (j ≤ i ∧ c ≤ i - j) ↔ c ≤ i - j := ⟨fun h => h.2, fun h => ⟨hji, h⟩⟩
          rw [ite_eq_right hn, e1, add_zero, add_zero]
          simp only [hiff, le_refl]
        · have e1 : i - j = 0 := by omega
          have hn : ¬ (j ≤ i ∧ c ≤ i - j) := by omega
          have hiff : (i < j ∧ c ≤ j - i) ↔ c ≤ j - i :=
            ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          rw [ite_eq_right hn, e1, zero_add, zero_add]
          simp only [hiff, le_refl]
    _ = ∑ j ∈ range n, (if j ≤ i ∧ c ≤ i - j then lam ^ (i - j) else 0) +
          ∑ j ∈ range n, (if i < j ∧ c ≤ j - i then lam ^ (j - i) else 0) :=
        Finset.sum_add_distrib
    _ ≤ lam ^ c / (1 - lam) + lam ^ c / (1 - lam) := add_le_add hL hR
    _ = 2 * lam ^ c / (1 - lam) := by ring

/-- Column sums of the kernel: `∑_i lam ^ |i - j| [|i - j| ≥ c] ≤ 2 lam ^ c / (1 - lam)`. -/
private lemma col_sum_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (c j n : ℕ) :
    ∑ i ∈ range n, kern lam c i j ≤ 2 * lam ^ c / (1 - lam) := by
  calc ∑ i ∈ range n, kern lam c i j = ∑ i ∈ range n, kern lam c j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold kern
        rw [Nat.add_comm (i - j)]
    _ ≤ _ := row_sum_le h0 h1 c j n

/-! ### Pointwise bounds -/

/-- AM-GM in the form `(x y) ^ s ≤ (x ^ (2 s) + y ^ (2 s)) / 2`. -/
private lemma mul_rpow_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) :
    (x * y) ^ s ≤ (x ^ (2 * s) + y ^ (2 * s)) / 2 := by
  rw [Real.mul_rpow hx hy]
  have hx2 : x ^ (2 * s) = (x ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hx, Real.rpow_two]
  have hy2 : y ^ (2 * s) = (y ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hy, Real.rpow_two]
  rw [hx2, hy2]
  nlinarith [sq_nonneg (x ^ s - y ^ s)]

/-- The upper bound `lam ^ |i - j| (a_i b_j e^{[i ≠ j]}) ^ {3/4}` of the decay lemma. -/
private noncomputable def U (a b : ℕ → ℝ) (lam : ℝ) (i j : ℕ) : ℝ :=
  lam ^ (i - j + (j - i)) * (a i * b j * (if i = j then 1 else exp 1)) ^ (3 / 4 : ℝ)

private lemma weight_nonneg (i j : ℕ) : 0 ≤ (if i = j then (1 : ℝ) else exp 1) := by
  split_ifs <;> positivity

private lemma weight_rpow_le (i j : ℕ) :
    (if i = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) ≤ exp 1 := by
  split_ifs
  · rw [Real.one_rpow]
    exact Real.one_le_exp zero_le_one
  · calc exp 1 ^ (3 / 4 : ℝ) ≤ exp 1 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) (by norm_num)
      _ = exp 1 := Real.rpow_one _

private lemma U_nonneg {a b : ℕ → ℝ} {lam : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h0 : 0 ≤ lam) (i j : ℕ) : 0 ≤ U a b lam i j :=
  mul_nonneg (pow_nonneg h0 _)
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg (ha i) (hb j)) (weight_nonneg i j)) _)

private lemma U_diag (a b : ℕ → ℝ) (lam : ℝ) (i : ℕ) :
    U a b lam i i = (a i * b i) ^ (3 / 4 : ℝ) := by
  simp [U]

private lemma U_le {a b : ℕ → ℝ} {lam : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h0 : 0 ≤ lam) (i j : ℕ) :
    U a b lam i j ≤
      exp 1 * lam ^ (i - j + (j - i)) * (a i ^ (3 / 2 : ℝ) + b j ^ (3 / 2 : ℝ)) / 2 := by
  unfold U
  rw [Real.mul_rpow (mul_nonneg (ha i) (hb j)) (weight_nonneg i j)]
  have h1 := mul_rpow_le_half_add (ha i) (hb j) (3 / 4 : ℝ)
  have h2 : (2 : ℝ) * (3 / 4) = 3 / 2 := by norm_num
  rw [h2] at h1
  have h3 := weight_rpow_le i j
  have h4 : 0 ≤ (if i = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (weight_nonneg i j) _
  have h5 : 0 ≤ (a i * b j) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (mul_nonneg (ha i) (hb j)) _
  have h6 : 0 ≤ lam ^ (i - j + (j - i)) := pow_nonneg h0 _
  have h7 : (a i * b j) ^ (3 / 4 : ℝ) * (if i = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) ≤
      (a i ^ (3 / 2 : ℝ) + b j ^ (3 / 2 : ℝ)) / 2 * exp 1 :=
    mul_le_mul h1 h3 h4 (div_nonneg (add_nonneg (Real.rpow_nonneg (ha i) _)
      (Real.rpow_nonneg (hb j) _)) zero_le_two)
  calc lam ^ (i - j + (j - i)) * ((a i * b j) ^ (3 / 4 : ℝ) *
        (if i = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ))
      ≤ lam ^ (i - j + (j - i)) * ((a i ^ (3 / 2 : ℝ) + b j ^ (3 / 2 : ℝ)) / 2 * exp 1) :=
        mul_le_mul_of_nonneg_left h7 h6
    _ = _ := by ring

/-- The bound on a term `U k j` with `j ≠ k`, using `a k ≤ 1`. -/
private lemma U_left_le {a b : ℕ → ℝ} {lam : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h0 : 0 ≤ lam) {k j : ℕ} (hak : a k ≤ 1) :
    U a b lam k j ≤ exp 1 * lam ^ (k - j + (j - k)) * b j ^ (3 / 4 : ℝ) := by
  unfold U
  rw [Real.mul_rpow (mul_nonneg (ha k) (hb j)) (weight_nonneg k j),
    Real.mul_rpow (ha k) (hb j)]
  have h1 : a k ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (ha k) hak (by norm_num)
  have h3 := weight_rpow_le k j
  have h4 : 0 ≤ (if k = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (weight_nonneg k j) _
  have h5 : 0 ≤ a k ^ (3 / 4 : ℝ) := Real.rpow_nonneg (ha k) _
  have h5' : 0 ≤ b j ^ (3 / 4 : ℝ) := Real.rpow_nonneg (hb j) _
  have h6 : 0 ≤ lam ^ (k - j + (j - k)) := pow_nonneg h0 _
  have h7 : a k ^ (3 / 4 : ℝ) * b j ^ (3 / 4 : ℝ) *
      (if k = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) ≤ 1 * b j ^ (3 / 4 : ℝ) * exp 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 h5') h3 h4 (by positivity)
  calc lam ^ (k - j + (j - k)) * (a k ^ (3 / 4 : ℝ) * b j ^ (3 / 4 : ℝ) *
        (if k = j then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ))
      ≤ lam ^ (k - j + (j - k)) * (1 * b j ^ (3 / 4 : ℝ) * exp 1) :=
        mul_le_mul_of_nonneg_left h7 h6
    _ = _ := by ring

/-- The bound on a term `U i k` with `i ≠ k`, using `b k ≤ 1`. -/
private lemma U_right_le {a b : ℕ → ℝ} {lam : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h0 : 0 ≤ lam) {i k : ℕ} (hbk : b k ≤ 1) :
    U a b lam i k ≤ exp 1 * lam ^ (i - k + (k - i)) * a i ^ (3 / 4 : ℝ) := by
  unfold U
  rw [Real.mul_rpow (mul_nonneg (ha i) (hb k)) (weight_nonneg i k),
    Real.mul_rpow (ha i) (hb k)]
  have h1 : b k ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (hb k) hbk (by norm_num)
  have h3 := weight_rpow_le i k
  have h4 : 0 ≤ (if i = k then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (weight_nonneg i k) _
  have h5 : 0 ≤ b k ^ (3 / 4 : ℝ) := Real.rpow_nonneg (hb k) _
  have h5' : 0 ≤ a i ^ (3 / 4 : ℝ) := Real.rpow_nonneg (ha i) _
  have h6 : 0 ≤ lam ^ (i - k + (k - i)) := pow_nonneg h0 _
  have h7 : a i ^ (3 / 4 : ℝ) * b k ^ (3 / 4 : ℝ) *
      (if i = k then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ) ≤ a i ^ (3 / 4 : ℝ) * 1 * exp 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 h5') h3 h4 (by positivity)
  calc lam ^ (i - k + (k - i)) * (a i ^ (3 / 4 : ℝ) * b k ^ (3 / 4 : ℝ) *
        (if i = k then (1 : ℝ) else exp 1) ^ (3 / 4 : ℝ))
      ≤ lam ^ (i - k + (k - i)) * (a i ^ (3 / 4 : ℝ) * 1 * exp 1) :=
        mul_le_mul_of_nonneg_left h7 h6
    _ = _ := by ring

/-! ### Global bounds on the sum of `U` -/

/-- Diagonal plus off-diagonal: `∑ U ≤ ∑_i (a_i b_i) ^ {3/4} + e · 2 lam / (1 - lam)`. -/
private lemma sum_U_le {n : ℕ} {a b : ℕ → ℝ} {lam : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (ha1 : ∀ i < n, a i ≤ 1) (hb1 : ∀ j < n, b j ≤ 1)
    (hsa : ∑ i ∈ range n, a i = 1) (hsb : ∑ j ∈ range n, b j = 1)
    (h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j ≤
      ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) + exp 1 * (2 * lam / (1 - lam)) := by
  have hpt : ∀ i ∈ range n, ∀ j ∈ range n, U a b lam i j ≤
      (if i = j then (a i * b i) ^ (3 / 4 : ℝ) else 0) +
        exp 1 / 2 * (a i * kern lam 1 i j + b j * kern lam 1 i j) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      simp [U_diag, kern]
    · rw [ite_eq_right hij, zero_add]
      have hd : 1 ≤ i - j + (j - i) := by omega
      have hk : kern lam 1 i j = lam ^ (i - j + (j - i)) := by unfold kern; rw [ite_eq_left hd]
      rw [hk]
      have hai : a i ^ (3 / 2 : ℝ) ≤ a i :=
        Real.rpow_le_self_of_le_one (ha i) (ha1 i (mem_range.1 hi)) (by norm_num)
      have hbj : b j ^ (3 / 2 : ℝ) ≤ b j :=
        Real.rpow_le_self_of_le_one (hb j) (hb1 j (mem_range.1 hj)) (by norm_num)
      have hU := U_le ha hb h0 i j
      have he : 0 ≤ exp 1 * lam ^ (i - j + (j - i)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hai hbj) he]
  have hrow : ∑ i ∈ range n, a i * ∑ j ∈ range n, kern lam 1 i j ≤ 2 * lam / (1 - lam) := by
    calc ∑ i ∈ range n, a i * ∑ j ∈ range n, kern lam 1 i j
        ≤ ∑ i ∈ range n, a i * (2 * lam ^ 1 / (1 - lam)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_sum_le h0 h1 1 i n) (ha i)
      _ = 2 * lam / (1 - lam) := by rw [← Finset.sum_mul, hsa, pow_one, one_mul]
  have hcol : ∑ j ∈ range n, b j * ∑ i ∈ range n, kern lam 1 i j ≤ 2 * lam / (1 - lam) := by
    calc ∑ j ∈ range n, b j * ∑ i ∈ range n, kern lam 1 i j
        ≤ ∑ j ∈ range n, b j * (2 * lam ^ 1 / (1 - lam)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (col_sum_le h0 h1 1 j n) (hb j)
      _ = 2 * lam / (1 - lam) := by rw [← Finset.sum_mul, hsb, pow_one, one_mul]
  calc ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j
      ≤ ∑ i ∈ range n, ∑ j ∈ range n, ((if i = j then (a i * b i) ^ (3 / 4 : ℝ) else 0) +
        exp 1 / 2 * (a i * kern lam 1 i j + b j * kern lam 1 i j)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) + exp 1 / 2 *
          (∑ i ∈ range n, a i * ∑ j ∈ range n, kern lam 1 i j +
            ∑ j ∈ range n, b j * ∑ i ∈ range n, kern lam 1 i j) := by
        have hd : ∑ i ∈ range n, ∑ j ∈ range n,
            (if i = j then (a i * b i) ^ (3 / 4 : ℝ) else 0) =
            ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.sum_ite_eq, hi]
        have h2 : ∑ i ∈ range n, ∑ j ∈ range n, exp 1 / 2 * (a i * kern lam 1 i j) =
            exp 1 / 2 * ∑ i ∈ range n, a i * ∑ j ∈ range n, kern lam 1 i j := by
          simp only [Finset.mul_sum]
        have h3 : ∑ i ∈ range n, ∑ j ∈ range n, exp 1 / 2 * (b j * kern lam 1 i j) =
            exp 1 / 2 * ∑ j ∈ range n, b j * ∑ i ∈ range n, kern lam 1 i j := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hd, h2, h3]
    _ ≤ ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) + exp 1 / 2 *
          (2 * lam / (1 - lam) + 2 * lam / (1 - lam)) := by
        gcongr
    _ = _ := by ring

/-! ### Bounds away from a fixed index `k` -/

/-- Pointwise bound on the terms of `U` with `|i - k| + |j - k| ≥ c`, for `c ≥ 1`. Here `r ≥ 0`
controls the off-`k` masses through `x ^ {3/2} ≤ x r ^ 2` and `x ^ {3/4} ≤ r ^ 3`. -/
private lemma far_pt {n k c : ℕ} {a b : ℕ → ℝ} {lam r : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (h0 : 0 ≤ lam) (hc : 1 ≤ c) (hak : a k ≤ 1) (hbk : b k ≤ 1)
    (hr : 0 ≤ r)
    (hA32 : ∀ i < n, i ≠ k → a i ^ (3 / 2 : ℝ) ≤ a i * r ^ 2)
    (hB32 : ∀ j < n, j ≠ k → b j ^ (3 / 2 : ℝ) ≤ b j * r ^ 2)
    (hA34 : ∀ i < n, i ≠ k → a i ^ (3 / 4 : ℝ) ≤ r ^ 3)
    (hB34 : ∀ j < n, j ≠ k → b j ^ (3 / 4 : ℝ) ≤ r ^ 3)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    (if c ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0) ≤
      exp 1 / 2 * r ^ 2 * ((if i = k then 0 else a i) * kern lam 0 i j +
        (if j = k then 0 else b j) * kern lam 0 i j) +
      (if i = k then 1 else 0) * (exp 1 * r ^ 3 * kern lam c j k) +
      (if j = k then 1 else 0) * (exp 1 * r ^ 3 * kern lam c i k) := by
  have he : 0 ≤ exp 1 := (exp_pos 1).le
  have hk0 := kern_nonneg h0 0 i j
  by_cases hik : i = k <;> by_cases hjk : j = k
  · -- `i = j = k`: the term is excluded.
    have h1 : 0 ≤ exp 1 * r ^ 3 * kern lam c j k :=
      mul_nonneg (by positivity) (kern_nonneg h0 _ _ _)
    have h2 : 0 ≤ exp 1 * r ^ 3 * kern lam c i k :=
      mul_nonneg (by positivity) (kern_nonneg h0 _ _ _)
    rw [ite_eq_right (by omega)]
    subst hik
    subst hjk
    simp only [↓reduceIte, zero_mul, one_mul, zero_add, add_zero, mul_zero]
    linarith
  · -- `i = k ≠ j`
    subst hik
    have hck := kern_nonneg h0 c j i
    simp only [↓reduceIte, hjk, zero_mul, one_mul, zero_add, add_zero, Nat.sub_self]
    have hG1 : 0 ≤ exp 1 / 2 * r ^ 2 * (b j * kern lam 0 i j) :=
      mul_nonneg (by positivity) (mul_nonneg (hb j) hk0)
    have hG2 : 0 ≤ exp 1 * r ^ 3 * kern lam c j i := by positivity
    by_cases hcd : c ≤ j - i + (i - j)
    · rw [ite_eq_left hcd]
      have hU := U_left_le ha hb h0 (k := i) (j := j) hak
      have hb34 := hB34 j hj hjk
      have hkern : kern lam c j i = lam ^ (i - j + (j - i)) := by
        unfold kern
        rw [ite_eq_left hcd, Nat.add_comm (j - i)]
      rw [hkern]
      have h6 : 0 ≤ exp 1 * lam ^ (i - j + (j - i)) := mul_nonneg he (pow_nonneg h0 _)
      have h7 := mul_le_mul_of_nonneg_left hb34 h6
      nlinarith
    · rw [ite_eq_right hcd]
      linarith
  · -- `j = k ≠ i`
    subst hjk
    have hck := kern_nonneg h0 c i j
    simp only [↓reduceIte, hik, zero_mul, one_mul, add_zero, Nat.sub_self]
    have hG1 : 0 ≤ exp 1 / 2 * r ^ 2 * (a i * kern lam 0 i j) :=
      mul_nonneg (by positivity) (mul_nonneg (ha i) hk0)
    have hG3 : 0 ≤ exp 1 * r ^ 3 * kern lam c i j := by positivity
    by_cases hcd : c ≤ i - j + (j - i)
    · rw [ite_eq_left hcd]
      have hU := U_right_le ha hb h0 (i := i) (k := j) hbk
      have ha34 := hA34 i hi hik
      have hkern : kern lam c i j = lam ^ (i - j + (j - i)) := by
        unfold kern
        rw [ite_eq_left hcd]
      rw [hkern]
      have h6 : 0 ≤ exp 1 * lam ^ (i - j + (j - i)) := mul_nonneg he (pow_nonneg h0 _)
      have h7 := mul_le_mul_of_nonneg_left ha34 h6
      nlinarith
    · rw [ite_eq_right hcd]
      linarith
  · -- `i ≠ k`, `j ≠ k`
    have hU := U_le ha hb h0 i j
    have hU0 := U_nonneg ha hb h0 i j
    have hle : (if c ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0) ≤
        U a b lam i j := by
      split_ifs
      · exact le_rfl
      · exact hU0
    have hkern : kern lam 0 i j = lam ^ (i - j + (j - i)) := by
      unfold kern
      rw [ite_eq_left (Nat.zero_le _)]
    simp only [hik, hjk, ↓reduceIte, zero_mul, add_zero]
    rw [hkern]
    have h6 : 0 ≤ exp 1 * lam ^ (i - j + (j - i)) := mul_nonneg he (pow_nonneg h0 _)
    have h7 := mul_le_mul_of_nonneg_left (add_le_add (hA32 i hi hik) (hB32 j hj hjk)) h6
    nlinarith

/-- **Decay lemma** (a form of Hauke-Treuer–Vazquez–Walker, *Proving the Duffin–Schaeffer conjecture
without GCD graphs*, arXiv:2404.15123v2, Lemma 3.2, for $q = 4$). Let $(a_i)$, $(b_j)$ be
probability vectors and $m$ a probability measure on $\{0, \dots, n-1\}^2$ with
$m(i, j) \le c_1 \lambda^{|i-j|} (a_i b_j e^{\mathbf{1}_{i \ne j}})^{3/4}$, where
$0 < \lambda < 1$ and $c_1 \le 1$. Then $1 \le c_1 (1 + 2e\lambda/(1-\lambda))$, and there are
absolute constants $A$, $\lambda_0 > 0$ such that, if $\lambda \le \lambda_0$, some $k < n$ has
$\sum_{|i-k| + |j-k| \ge 2} m(i, j) \le A(\lambda^6 + \lambda^5)$. The proof takes
$A = 128^7$ and $\lambda_0 = 10^{-5}$. -/
theorem decayStatement : DecayStatement := by
  refine ⟨128 ^ 7, 1 / 100000, by norm_num, ?_⟩
  intro n a b m c₁ lam ha hb hm hsa hsb hsm hl0 hl1 hc1 hmle
  have h0 : 0 ≤ lam := hl0.le
  have ha1 : ∀ i < n, a i ≤ 1 := fun i hi =>
    hsa ▸ Finset.single_le_sum (fun j _ => ha j) (mem_range.2 hi)
  have hb1 : ∀ j < n, b j ≤ 1 := fun j hj =>
    hsb ▸ Finset.single_le_sum (fun i _ => hb i) (mem_range.2 hj)
  have hmc : ∀ i < n, ∀ j < n, m i j ≤ c₁ * U a b lam i j := by
    intro i hi j hj
    unfold U
    rw [← mul_assoc]
    exact hmle i hi j hj
  have hmU : ∀ i < n, ∀ j < n, m i j ≤ U a b lam i j := by
    intro i hi j hj
    have h := hmc i hi j hj
    have hU := mul_le_mul_of_nonneg_right hc1 (U_nonneg ha hb h0 i j)
    linarith
  have hSU0 : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => U_nonneg ha hb h0 i j
  have hSUm : 1 ≤ ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j := by
    rw [← hsm]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      hmU i (mem_range.1 hi) j (mem_range.1 hj)
  have hSc : 1 ≤ c₁ * ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j := by
    calc (1 : ℝ) = ∑ i ∈ range n, ∑ j ∈ range n, m i j := hsm.symm
      _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, c₁ * U a b lam i j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hmc i (mem_range.1 hi) j (mem_range.1 hj)
      _ = c₁ * ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j := by simp only [Finset.mul_sum]
  have hdiag1 : ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) ≤ 1 := by
    calc ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) ≤ ∑ i ∈ range n, (a i + b i) / 2 :=
          Finset.sum_le_sum fun i hi => by
            have h := mul_rpow_le_half_add (ha i) (hb i) (3 / 4 : ℝ)
            rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] at h
            have h1 := Real.rpow_le_self_of_le_one (ha i) (ha1 i (mem_range.1 hi))
              (by norm_num : (1 : ℝ) ≤ 3 / 2)
            have h2 := Real.rpow_le_self_of_le_one (hb i) (hb1 i (mem_range.1 hi))
              (by norm_num : (1 : ℝ) ≤ 3 / 2)
            linarith
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hsa, hsb]; norm_num
  have hSUle := sum_U_le ha hb ha1 hb1 hsa hsb h0 hl1
  have hK : ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j ≤ 1 + 2 * exp 1 * lam / (1 - lam) := by
    have : exp 1 * (2 * lam / (1 - lam)) = 2 * exp 1 * lam / (1 - lam) := by ring
    linarith
  refine ⟨?_, ?_⟩
  · by_cases hc : 0 ≤ c₁
    · exact hSc.trans (mul_le_mul_of_nonneg_left hK hc)
    · exfalso
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc.le hSU0
      rw [zero_mul] at this
      linarith
  intro hlam
  have hl2 : lam ≤ 1 / 2 := by linarith
  have hgeo : ∀ c : ℕ, 2 * lam ^ c / (1 - lam) ≤ 4 * lam ^ c := fun c => by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hl2 (pow_nonneg h0 c)
    have := pow_nonneg h0 c
    linarith
  have he3 : exp 1 < 3 := Real.exp_one_lt_three
  have he0 : 0 ≤ exp 1 := (exp_pos 1).le
  have hne : (range n).Nonempty := by
    rw [Finset.nonempty_range_iff]
    rintro rfl
    simp at hsa
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (range n) (fun i => a i * b i) hne
  have hkn := mem_range.1 hk
  refine ⟨k, hkn, ?_⟩
  have hak1 := ha1 k hkn
  have hbk1 := hb1 k hkn
  have hp0 : 0 ≤ a k * b k := mul_nonneg (ha k) (hb k)
  have hpa : a k * b k ≤ a k := mul_le_of_le_one_right (ha k) hbk1
  have hpb : a k * b k ≤ b k := mul_le_of_le_one_left (hb k) hak1
  -- Step 1: the diagonal is dominated by the largest diagonal entry.
  have hdiag : ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ) ≤ (a k * b k) ^ (1 / 4 : ℝ) := by
    calc ∑ i ∈ range n, (a i * b i) ^ (3 / 4 : ℝ)
        ≤ ∑ i ∈ range n, (a k * b k) ^ (1 / 4 : ℝ) * ((a i + b i) / 2) :=
          Finset.sum_le_sum fun i hi => by
            have hx : 0 ≤ a i * b i := mul_nonneg (ha i) (hb i)
            rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num)]
            have h1 : (a i * b i) ^ (1 / 4 : ℝ) ≤ (a k * b k) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hx (hkmax i hi) (by norm_num)
            have h2 := mul_rpow_le_half_add (ha i) (hb i) (1 / 2 : ℝ)
            rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h2
            exact mul_le_mul h1 h2 (Real.rpow_nonneg hx _) (Real.rpow_nonneg hp0 _)
      _ = (a k * b k) ^ (1 / 4 : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hsa, hsb]
        norm_num
  have hq : 1 - 12 * lam ≤ (a k * b k) ^ (1 / 4 : ℝ) := by
    have h4 := hgeo 1
    rw [pow_one] at h4
    have h5 : exp 1 * (2 * lam / (1 - lam)) ≤ 3 * (4 * lam) :=
      mul_le_mul he3.le h4 (div_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hq0 : 0 ≤ (a k * b k) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hp0 _
  have hq1 : (a k * b k) ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hp0 (hpa.trans hak1) (by norm_num)
  have hpq : ((a k * b k) ^ (1 / 4 : ℝ)) ^ 4 = a k * b k := by
    have := Real.rpow_inv_natCast_pow hp0 (n := 4) (by norm_num)
    rwa [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at this
  have h1p : 1 - a k * b k ≤ 48 * lam := by
    set q := (a k * b k) ^ (1 / 4 : ℝ)
    have e : 1 - q ^ 4 = (1 - q) * (1 + q + q ^ 2 + q ^ 3) := by ring
    have hb4 : 1 + q + q ^ 2 + q ^ 3 ≤ 4 := by
      have := pow_le_one₀ (n := 2) hq0 hq1
      have := pow_le_one₀ (n := 3) hq0 hq1
      linarith
    have : (1 - q) * (1 + q + q ^ 2 + q ^ 3) ≤ (1 - q) * 4 :=
      mul_le_mul_of_nonneg_left hb4 (by linarith)
    rw [← hpq]
    linarith
  -- The off-`k` mass `η` and its fourth root `r`.
  set η := (1 - a k) + (1 - b k) with hη
  have hη0 : 0 ≤ η := by linarith
  have hη2 : η ≤ 2 := by linarith [ha k, hb k]
  have hηle : η ≤ 96 * lam := by linarith
  set r := η ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hη0 _
  have hr4 : r ^ 4 = η := by
    have := Real.rpow_inv_natCast_pow hη0 (n := 4) (by norm_num)
    rwa [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at this
  have hr2 : r ^ 2 = η ^ (1 / 2 : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hη0]
    norm_num
  have hr3 : r ^ 3 = η ^ (3 / 4 : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hη0]
    norm_num
  have hai : ∀ i < n, i ≠ k → a i ≤ η := by
    intro i hi hik
    have h := Finset.add_sum_erase (range n) a hk
    have h2 := Finset.single_le_sum (f := a) (fun j _ => ha j)
      (Finset.mem_erase.2 ⟨hik, mem_range.2 hi⟩)
    linarith
  have hbi : ∀ j < n, j ≠ k → b j ≤ η := by
    intro j hj hjk
    have h := Finset.add_sum_erase (range n) b hk
    have h2 := Finset.single_le_sum (f := b) (fun i _ => hb i)
      (Finset.mem_erase.2 ⟨hjk, mem_range.2 hj⟩)
    linarith
  have h32 : ∀ x : ℝ, 0 ≤ x → x ≤ η → x ^ (3 / 2 : ℝ) ≤ x * r ^ 2 := by
    intro x hx hxη
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
      Real.rpow_one, hr2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxη (by norm_num)) hx
  have h34 : ∀ x : ℝ, 0 ≤ x → x ≤ η → x ^ (3 / 4 : ℝ) ≤ r ^ 3 := fun x hx hxη => by
    rw [hr3]
    exact Real.rpow_le_rpow hx hxη (by norm_num)
  have hSA : ∑ i ∈ range n, (if i = k then 0 else a i) = 1 - a k := by
    have h1 : ∑ i ∈ range n, (if i = k then 0 else a i) +
        ∑ i ∈ range n, (if i = k then a i else 0) = ∑ i ∈ range n, a i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have h2 : ∑ i ∈ range n, (if i = k then a i else 0) = a k := by
      rw [Finset.sum_ite_eq']
      simp [hk]
    linarith
  have hSB : ∑ j ∈ range n, (if j = k then 0 else b j) = 1 - b k := by
    have h1 : ∑ j ∈ range n, (if j = k then 0 else b j) +
        ∑ j ∈ range n, (if j = k then b j else 0) = ∑ j ∈ range n, b j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h2 : ∑ j ∈ range n, (if j = k then b j else 0) = b k := by
      rw [Finset.sum_ite_eq']
      simp [hk]
    linarith
  -- The mass of `U` away from `k`.
  have hF : ∀ c : ℕ, 1 ≤ c → ∑ i ∈ range n, ∑ j ∈ range n,
      (if c ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0) ≤
        6 * r ^ 6 + 24 * lam ^ c * r ^ 3 := by
    intro c hc
    have s1 : ∑ i ∈ range n, ∑ j ∈ range n, exp 1 / 2 * r ^ 2 *
        ((if i = k then 0 else a i) * kern lam 0 i j +
          (if j = k then 0 else b j) * kern lam 0 i j) =
        exp 1 / 2 * r ^ 2 *
          (∑ i ∈ range n, (if i = k then 0 else a i) * ∑ j ∈ range n, kern lam 0 i j +
            ∑ j ∈ range n, (if j = k then 0 else b j) * ∑ i ∈ range n, kern lam 0 i j) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
      · rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    have s2 : ∑ i ∈ range n, ∑ j ∈ range n,
        (if i = k then (1 : ℝ) else 0) * (exp 1 * r ^ 3 * kern lam c j k) =
        exp 1 * r ^ 3 * ∑ j ∈ range n, kern lam c j k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hkn]
    have s3 : ∑ i ∈ range n, ∑ j ∈ range n,
        (if j = k then (1 : ℝ) else 0) * (exp 1 * r ^ 3 * kern lam c i k) =
        exp 1 * r ^ 3 * ∑ i ∈ range n, kern lam c i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hkn]
    have hrowA : ∑ i ∈ range n, (if i = k then 0 else a i) * ∑ j ∈ range n, kern lam 0 i j ≤
        (1 - a k) * 4 := by
      rw [← hSA, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ?_
      · have := row_sum_le h0 hl1 0 i n
        have := hgeo 0
        linarith
      · split_ifs <;> simp [ha i]
    have hcolB : ∑ j ∈ range n, (if j = k then 0 else b j) * ∑ i ∈ range n, kern lam 0 i j ≤
        (1 - b k) * 4 := by
      rw [← hSB, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ?_
      · have := col_sum_le h0 hl1 0 j n
        have := hgeo 0
        linarith
      · split_ifs <;> simp [hb j]
    have hck1 : ∑ j ∈ range n, kern lam c j k ≤ 4 * lam ^ c :=
      (col_sum_le h0 hl1 c k n).trans (hgeo c)
    have hck2 : ∑ i ∈ range n, kern lam c i k ≤ 4 * lam ^ c :=
      (col_sum_le h0 hl1 c k n).trans (hgeo c)
    calc ∑ i ∈ range n, ∑ j ∈ range n,
          (if c ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0)
        ≤ ∑ i ∈ range n, ∑ j ∈ range n,
          (exp 1 / 2 * r ^ 2 * ((if i = k then 0 else a i) * kern lam 0 i j +
            (if j = k then 0 else b j) * kern lam 0 i j) +
          (if i = k then 1 else 0) * (exp 1 * r ^ 3 * kern lam c j k) +
          (if j = k then 1 else 0) * (exp 1 * r ^ 3 * kern lam c i k)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            far_pt ha hb h0 hc hak1 hbk1 hr0
              (fun i hi hik => h32 _ (ha i) (hai i hi hik))
              (fun j hj hjk => h32 _ (hb j) (hbi j hj hjk))
              (fun i hi hik => h34 _ (ha i) (hai i hi hik))
              (fun j hj hjk => h34 _ (hb j) (hbi j hj hjk))
              (mem_range.1 hi) (mem_range.1 hj)
      _ = exp 1 / 2 * r ^ 2 *
            (∑ i ∈ range n, (if i = k then 0 else a i) * ∑ j ∈ range n, kern lam 0 i j +
              ∑ j ∈ range n, (if j = k then 0 else b j) * ∑ i ∈ range n, kern lam 0 i j) +
          exp 1 * r ^ 3 * ∑ j ∈ range n, kern lam c j k +
          exp 1 * r ^ 3 * ∑ i ∈ range n, kern lam c i k := by
        simp only [Finset.sum_add_distrib]
        rw [s1, s2, s3]
      _ ≤ exp 1 / 2 * r ^ 2 * ((1 - a k) * 4 + (1 - b k) * 4) +
          exp 1 * r ^ 3 * (4 * lam ^ c) + exp 1 * r ^ 3 * (4 * lam ^ c) := by
        have hr2' : 0 ≤ exp 1 / 2 * r ^ 2 := by positivity
        have hr3' : 0 ≤ exp 1 * r ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add hrowA hcolB) hr2'
        have := mul_le_mul_of_nonneg_left hck1 hr3'
        have := mul_le_mul_of_nonneg_left hck2 hr3'
        linarith
      _ = 2 * exp 1 * (r ^ 2 * η) + 8 * exp 1 * (lam ^ c * r ^ 3) := by ring
      _ ≤ 2 * 3 * (r ^ 2 * η) + 8 * 3 * (lam ^ c * r ^ 3) := by
        have h1 := mul_le_mul_of_nonneg_right he3.le (by positivity : (0 : ℝ) ≤ r ^ 2 * η)
        have h2 := mul_le_mul_of_nonneg_right he3.le
          (by positivity : (0 : ℝ) ≤ lam ^ c * r ^ 3)
        linarith
      _ = 6 * r ^ 6 + 24 * lam ^ c * r ^ 3 := by rw [← hr4]; ring
  -- Step 2: the refined inequality gives `r ≤ 128 λ`.
  have hsplit : ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j ≤
      ∑ i ∈ range n, ∑ j ∈ range n,
        (if 1 ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0) +
      U a b lam k k := by
    calc ∑ i ∈ range n, ∑ j ∈ range n, U a b lam i j
        ≤ ∑ i ∈ range n, ∑ j ∈ range n,
          ((if 1 ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0) +
            (if i = k then (if j = k then U a b lam k k else 0) else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            by_cases h : 1 ≤ (i - k + (k - i)) + (j - k + (k - j))
            · rw [ite_eq_left h]
              have : 0 ≤ (if i = k then (if j = k then U a b lam k k else 0) else 0) := by
                split_ifs <;> simp [U_nonneg ha hb h0]
              linarith
            · rw [ite_eq_right h]
              have hik : i = k := by omega
              have hjk : j = k := by omega
              subst hik hjk
              simp
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        simp [hkn]
  have hUkk : U a b lam k k ≤ 1 - 3 / 8 * η := by
    rw [U_diag]
    have hpη : a k * b k ≤ 1 + (-(η / 2)) := by linarith
    have h1 := Real.rpow_le_rpow hp0 hpη (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 := rpow_one_add_le_one_add_mul_self (by linarith : (-1 : ℝ) ≤ -(η / 2))
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    linarith
  have hF1 := hF 1 le_rfl
  rw [pow_one] at hF1
  have hr2le : r ^ 2 ≤ 1 / 32 := by
    by_contra h
    push Not at h
    have h3 : (1 / 32 : ℝ) ^ 2 < (r ^ 2) ^ 2 := pow_lt_pow_left₀ h (by norm_num) two_ne_zero
    have : (r ^ 2) ^ 2 = r ^ 4 := by ring
    linarith
  have hkey : 3 / 16 * r ^ 4 ≤ 24 * lam * r ^ 3 := by
    have h6 : 6 * r ^ 6 ≤ 3 / 16 * r ^ 4 := by
      have : r ^ 6 = r ^ 4 * r ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hr2le (pow_nonneg hr0 4)
      linarith
    linarith
  have hr128 : r ≤ 128 * lam := by
    by_contra h
    push Not at h
    have hr3pos : 0 < r ^ 3 := pow_pos (lt_of_le_of_lt (by positivity) h) 3
    have : r ^ 4 = r * r ^ 3 := by ring
    have := mul_lt_mul_of_pos_right h hr3pos
    linarith
  -- Step 3: the mass of `m` away from `k`.
  have hF2 := hF 2 (by norm_num)
  calc ∑ i ∈ range n, ∑ j ∈ range n,
        (if 2 ≤ (i - k + (k - i)) + (j - k + (k - j)) then m i j else 0)
      ≤ ∑ i ∈ range n, ∑ j ∈ range n,
        (if 2 ≤ (i - k + (k - i)) + (j - k + (k - j)) then U a b lam i j else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
          split_ifs
          · exact hmU i (mem_range.1 hi) j (mem_range.1 hj)
          · exact le_rfl
    _ ≤ 6 * r ^ 6 + 24 * lam ^ 2 * r ^ 3 := hF2
    _ ≤ 6 * (128 * lam) ^ 6 + 24 * lam ^ 2 * (128 * lam) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr128 6) (by norm_num))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr128 3) (by positivity))
    _ = 6 * 128 ^ 6 * lam ^ 6 + 24 * 128 ^ 3 * lam ^ 5 := by ring
    _ ≤ 128 ^ 7 * (lam ^ 6 + lam ^ 5) := by
        have := pow_pos hl0 5
        have := pow_pos hl0 6
        linarith

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
