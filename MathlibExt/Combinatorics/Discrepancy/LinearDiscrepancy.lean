/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Discrepancy.FullColoring
import Mathlib.Algebra.BigOperators.Field

/-!
# Linear discrepancy with weights

This file proves `exists_sign_vector_abs_sum_sub_le`, a form of Spencer's theorem in the shape
used by Balister, Bollobás, Morris, Sahasrabudhe and Tiba (*Flat Littlewood polynomials exist*,
Corollary 4.2, with other constants), for an arbitrary starting point $x_0 \in [-1, 1]^n$.

The proof avoids the partial coloring theorem of Lovett and Meka. Full colorings of subsets
come from the counting argument of Beck and Spencer (`hereditary_coloring`). For a fractional
starting point, write $p = (x_0 + 1)/2 \in [0, 1]^n$, truncate it to $2^{-n}\mathbb{Z}$, and
remove one binary digit at a time: at level $\ell$ the coordinates with an odd numerator are
moved by $\pm 2^{-\ell}$ according to a full coloring of that set of coordinates. The errors
form a geometric series.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Discrepancy

open Real Finset

/-- **Rounding binary digits.** Suppose every set of coordinates has a coloring $x = \pm 1$ on
it with $|\sum_{i \in S} x_i u_{j,i}| \le E_j$. Then for every $m \in \{0, \ldots, 2^\ell\}^\beta$
some $e \in \{0, 1\}^\beta$ has
$|\sum_i (e_i - m_i/2^\ell) u_{j,i}| \le (1 - 2^{-\ell}) E_j$ for every $j$. -/
private theorem round_levels {β ι : Type*} [Fintype β] (u : ι → β → ℝ) (E : ι → ℝ)
    (hcol : ∀ S : Finset β, ∃ x : β → ℝ, (∀ i ∈ S, x i = 1 ∨ x i = -1) ∧
      ∀ j, |∑ i ∈ S, x i * u j i| ≤ E j) :
    ∀ (ℓ : ℕ) (m : β → ℤ), (∀ i, 0 ≤ m i ∧ m i ≤ 2 ^ ℓ) →
      ∃ e : β → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧
        ∀ j, |∑ i, ((e i : ℝ) - m i / 2 ^ ℓ) * u j i| ≤ (1 - (1 / 2) ^ ℓ) * E j := by
  classical
  have hE : ∀ j, 0 ≤ E j := by
    obtain ⟨_, _, hx⟩ := hcol ∅
    intro j
    simpa using hx j
  intro ℓ
  induction ℓ with
  | zero =>
    intro m hm
    refine ⟨m, fun i => ?_, fun j => by simp⟩
    have h := hm i
    rw [pow_zero] at h
    omega
  | succ ℓ ih =>
    intro m hm
    obtain ⟨T, hT⟩ : ∃ T : Finset β, ∀ i, i ∈ T ↔ m i % 2 = 1 :=
      ⟨univ.filter (fun i => m i % 2 = 1), fun i => by simp⟩
    obtain ⟨x, hx, hxb⟩ := hcol T
    obtain ⟨s, hs⟩ : ∃ s : β → ℤ, ∀ i, (s i = 1 ∨ s i = -1) ∧ (i ∈ T → (s i : ℝ) = x i) := by
      refine ⟨fun i => if x i = 1 then 1 else -1, fun i => ⟨?_, fun hi => ?_⟩⟩
      · beta_reduce
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · beta_reduce
        rcases hx i hi with h | h <;> norm_num [h]
    have hm' : ∀ i, ∃ k : ℤ, 2 * k = m i + (if i ∈ T then s i else 0) ∧ 0 ≤ k ∧ k ≤ 2 ^ ℓ := by
      intro i
      have h1 := hm i
      rw [pow_succ] at h1
      have h2 := (hs i).1
      refine ⟨(m i + (if i ∈ T then s i else 0)) / 2, ?_⟩
      generalize (2 : ℤ) ^ ℓ = P at h1 ⊢
      by_cases hi : i ∈ T
      · have h3 := (hT i).mp hi
        simp only [hi, ↓reduceIte]
        omega
      · have h3 : ¬ m i % 2 = 1 := fun h => hi ((hT i).mpr h)
        simp only [hi, ↓reduceIte]
        omega
    choose m' hm'' using hm'
    obtain ⟨e, he, heb⟩ := ih m' fun i => ⟨(hm'' i).2.1, (hm'' i).2.2⟩
    refine ⟨e, he, fun j => ?_⟩
    have hpt : ∀ i, ((e i : ℝ) - m i / 2 ^ (ℓ + 1)) * u j i =
        ((e i : ℝ) - m' i / 2 ^ ℓ) * u j i + (if i ∈ T then x i * u j i else 0) / 2 ^ (ℓ + 1) := by
      intro i
      have hc := congrArg (fun z : ℤ => (z : ℝ)) (hm'' i).1
      push_cast at hc
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte] at hc ⊢
        rw [(hs i).2 hi] at hc
        have hmi : (m i : ℝ) = 2 * m' i - x i := by linarith
        rw [hmi, pow_succ]
        field_simp
        ring
      · simp only [hi, ↓reduceIte] at hc ⊢
        have hmi : (m i : ℝ) = 2 * m' i := by linarith
        rw [hmi, pow_succ]
        field_simp
        ring
    have hsum : ∑ i, ((e i : ℝ) - m i / 2 ^ (ℓ + 1)) * u j i =
        ∑ i, ((e i : ℝ) - m' i / 2 ^ ℓ) * u j i + (∑ i ∈ T, x i * u j i) / 2 ^ (ℓ + 1) := by
      rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib, ← Finset.sum_div, sum_ite_mem,
        univ_inter]
    rw [hsum]
    have hq : (1 / 2 : ℝ) ^ (ℓ + 1) = (1 / 2) ^ ℓ / 2 := by
      rw [pow_succ]
      ring
    have hB : |(∑ i ∈ T, x i * u j i) / 2 ^ (ℓ + 1)| ≤ E j * (1 / 2) ^ (ℓ + 1) := by
      have h2 : (0 : ℝ) < 2 ^ (ℓ + 1) := by positivity
      rw [abs_div, abs_of_pos h2, one_div_pow, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (hxb j) h2.le
    have hq' : E j * (1 / 2) ^ (ℓ + 1) = E j * (1 / 2) ^ ℓ / 2 := by
      rw [hq]
      ring
    have hA := heb j
    have hadd := abs_add_le (∑ i, ((e i : ℝ) - m' i / 2 ^ ℓ) * u j i)
      ((∑ i ∈ T, x i * u j i) / 2 ^ (ℓ + 1))
    nlinarith

/-- **Linear discrepancy with weights (after Spencer; a form of Balister et al., Corollary 4.2 with
constants derived here).** Let $v_j \in \mathbb{R}^n$ be finitely many vectors, $x_0 \in [-1, 1]^n$
and $c_j \ge 0$ with $\sum_j e^{-c_j^2/16384} \le n/96$. Then some $x \in \{-1, 1\}^n$ has
$|\langle x - x_0, v_j\rangle| \le (c_j + 4354)\sqrt n \max_i |v_{j,i}|$ for every $j$. -/
theorem exists_sign_vector_abs_sum_sub_le {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (c : ι → ℝ) (x₀ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (hx₀ : ∀ i, |x₀ i| ≤ 1)
    (hsum : ∑ j, exp (-(c j) ^ 2 / 16384) ≤ n / 96) :
    ∃ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) ∧
      ∀ j, |∑ i, (x i - x₀ i) * v j i| ≤ (c j + 4354) * √n * ‖v j‖ := by
  classical
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, ∀ j, M j = if v j = 0 then 1 else ‖v j‖ :=
    ⟨_, fun _ => rfl⟩
  have hM : ∀ j, 0 < M j := by
    intro j
    rw [hMdef]
    split_ifs with h
    · norm_num
    · exact norm_pos_iff.mpr h
  have hu : ∀ j i, |v j i| ≤ M j := by
    intro j i
    rw [hMdef]
    split_ifs with h
    · simp [h]
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (v j) i
  have hsum' : ∑ j, exp (-(c j / 2) ^ 2 / 4096) ≤ n / 96 := by
    have e : ∀ j, -(c j / 2) ^ 2 / 4096 = -(c j) ^ 2 / 16384 := fun j => by ring
    simp only [e]
    exact hsum
  have hcol : ∀ S : Finset (Fin n), ∃ x : Fin n → ℝ, (∀ i ∈ S, x i = 1 ∨ x i = -1) ∧
      ∀ j, |∑ i ∈ S, x i * v j i| ≤ (c j / 2 + 2176) * √(n : ℝ) * M j := by
    intro S
    have hS : (#S : ℝ) ≤ n := by
      have h := card_le_univ S
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    exact hereditary_coloring v M hM hu S hS (fun j => c j / 2)
      (fun j => by linarith [hc j]) hsum'
  have hp0 : ∀ i, 0 ≤ (x₀ i + 1) / 2 := fun i => by
    linarith [(abs_le.mp (hx₀ i)).1]
  have hp1 : ∀ i, (x₀ i + 1) / 2 ≤ 1 := fun i => by
    linarith [(abs_le.mp (hx₀ i)).2]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hm : ∀ i, 0 ≤ ⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ ∧
      ⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ ≤ 2 ^ n := by
    intro i
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg h2n.le (hp0 i)), ?_⟩
    have h : ((⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n :=
      (Int.floor_le _).trans (by nlinarith [hp1 i])
    exact_mod_cast h
  obtain ⟨e, he, heb⟩ := round_levels v (fun j => (c j / 2 + 2176) * √(n : ℝ) * M j) hcol n
    (fun i => ⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋) hm
  refine ⟨fun i => 2 * (e i : ℝ) - 1, fun i => ?_, fun j => ?_⟩
  · rcases he i with h | h <;> norm_num [h]
  have hfl : ∀ i, |(⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n - (x₀ i + 1) / 2| ≤
      1 / 2 ^ n := by
    intro i
    have h1 := Int.floor_le ((2 : ℝ) ^ n * ((x₀ i + 1) / 2))
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * ((x₀ i + 1) / 2))
    have e : (⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n - (x₀ i + 1) / 2 =
        ((⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) - 2 ^ n * ((x₀ i + 1) / 2)) / 2 ^ n := by
      field_simp
    rw [e, abs_div, abs_of_pos h2n]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h2n.le
  have htr : |∑ i, ((⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n - (x₀ i + 1) / 2) * v j i|
      ≤ √(n : ℝ) * M j := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |((⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n - (x₀ i + 1) / 2) * v j i|
        ≤ ∑ _i : Fin n, 1 / 2 ^ n * M j := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hfl i) (hu j i) (abs_nonneg _) (by positivity)
      _ = n / 2 ^ n * M j := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ √(n : ℝ) * M j := by
          refine mul_le_mul_of_nonneg_right ?_ (hM j).le
          rw [div_le_iff₀ h2n]
          have hlt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
          have hsq : √(n : ℝ) ≤ 2 ^ n := by
            rw [sqrt_le_left h2n.le]
            have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
            nlinarith
          calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (mul_self_sqrt (Nat.cast_nonneg n)).symm
            _ ≤ √(n : ℝ) * 2 ^ n := mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _)
  have hid : ∑ i, (2 * (e i : ℝ) - 1 - x₀ i) * v j i =
      2 * (∑ i, ((e i : ℝ) - (⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n) * v j i +
        ∑ i, ((⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n - (x₀ i + 1) / 2) * v j i) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hmain : |∑ i, (2 * (e i : ℝ) - 1 - x₀ i) * v j i| ≤ (c j + 4354) * √(n : ℝ) * M j := by
    rw [hid, abs_mul, abs_two]
    have hA := heb j
    have hadd := abs_add_le
      (∑ i, ((e i : ℝ) - (⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n) * v j i)
      (∑ i, ((⌊(2 : ℝ) ^ n * ((x₀ i + 1) / 2)⌋ : ℝ) / 2 ^ n - (x₀ i + 1) / 2) * v j i)
    have hE : 0 ≤ (c j / 2 + 2176) * √(n : ℝ) * M j :=
      mul_nonneg (mul_nonneg (by linarith [hc j]) (sqrt_nonneg _)) (hM j).le
    have hpow : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
    nlinarith [mul_nonneg hpow hE]
  by_cases hv : v j = 0
  · simp [hv]
  · have hMj : M j = ‖v j‖ := by simp only [hMdef, hv, ↓reduceIte]
    rw [← hMj]
    exact hmain

end MathlibExt.Combinatorics.Discrepancy
