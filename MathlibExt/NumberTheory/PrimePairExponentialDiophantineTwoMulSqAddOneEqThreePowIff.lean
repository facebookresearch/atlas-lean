/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ZsqrtdNegTwoPrimes

/-!
# Solutions of $2x^2 + 1 = 3^y$

The natural-number solutions are $(0, 0)$, $(1, 1)$, $(2, 2)$ and $(11, 5)$.
Factoring in $\mathbb{Z}[\sqrt{-2}]$ reduces the equation to powers of
$1 + \sqrt{-2}$ with real part $\pm 1$. Congruences modulo powers of two
restrict their exponents to $0$, $1$, $2$ and $5$.

Source: Jing Zhang and Yuan Li, *On the Equation
(-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024),
Article A64, Lemma 9.
-/

namespace MetaMathlibExt

local notation "δ" => (⟨1, 1⟩ : ℤ√(-2 : ℤ))

private theorem linear_power (α : ℤ√(-2 : ℤ)) (M u a b : ℤ)
    (hu : M ∣ u ^ 2) (ha : α.re ≡ 1 + a * u [ZMOD M])
    (hb : α.im ≡ b * u [ZMOD M]) (m : ℕ) :
    (α ^ m).re ≡ 1 + (m : ℤ) * a * u [ZMOD M] ∧
    (α ^ m).im ≡ (m : ℤ) * b * u [ZMOD M] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    refine ⟨((ih.1.mul ha).add (((Int.ModEq.refl (-2)).mul ih.2).mul hb)).trans ?_,
      ((ih.1.mul hb).add (ih.2.mul ha)).trans ?_⟩
    · rw [Int.modEq_iff_dvd]
      convert hu.mul_left ((m : ℤ) * (2 * b ^ 2 - a ^ 2)) using 1
      push_cast
      ring
    · rw [Int.modEq_iff_dvd]
      convert hu.mul_left (-2 * (m : ℤ) * a * b) using 1
      push_cast
      ring

private theorem power_two_components (k : ℕ) (hk : 3 ≤ k) :
    (δ ^ (2 ^ k)).re ≡ 1 + 2 ^ (k + 1) [ZMOD (2 : ℤ) ^ (k + 3)] ∧
    (δ ^ (2 ^ k)).im ≡ 7 * 2 ^ k [ZMOD (2 : ℤ) ^ (k + 3)] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp ih.1
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ih.2
    have hu : (2 : ℤ) ^ k = 8 * 2 ^ (k - 3) := by
      conv_lhs => rw [show k = (k - 3) + 3 by omega]
      rw [pow_add]; ring
    have hA : (δ ^ (2 ^ k)).re = 1 + 2 * 2 ^ k - 8 * 2 ^ k * s := by
      norm_num [pow_add] at hs
      linear_combination -hs
    have hB : (δ ^ (2 ^ k)).im = 7 * 2 ^ k - 8 * 2 ^ k * t := by
      norm_num [pow_add] at ht
      linear_combination -ht
    have hexp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    rw [hexp, pow_add δ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    refine ⟨?_, ?_⟩ <;> rw [Int.modEq_iff_dvd, hA, hB]
    · refine ⟨s + 2 ^ (k - 3) * (47 + 16 * s - 32 * s ^ 2 - 112 * t + 64 * t ^ 2), ?_⟩
      simp only [pow_add]
      rw [hu]
      ring
    · refine ⟨t + 2 ^ (k - 3) * (-14 + 16 * t + 56 * s - 64 * s * t), ?_⟩
      simp only [pow_add]
      rw [hu]
      ring

private theorem shifted_real (k : ℕ) (hk : 3 ≤ k) (m a : ℕ) :
    (δ ^ (2 ^ k * m + a)).re ≡ (δ ^ a).re +
      (2 * (δ ^ a).re - 14 * (δ ^ a).im) * (m : ℤ) * 2 ^ k
      [ZMOD (2 : ℤ) ^ (k + 3)] := by
  have hu : (2 : ℤ) ^ (k + 3) ∣ (2 ^ k) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have hc := power_two_components k hk
  have hA : (δ ^ (2 ^ k)).re ≡ 1 + 2 * 2 ^ k [ZMOD (2 : ℤ) ^ (k + 3)] := by
    simpa only [pow_succ, mul_comm] using hc.1
  obtain ⟨hA, hB⟩ := linear_power (δ ^ (2 ^ k)) _ (2 ^ k) 2 7 hu hA hc.2 m
  rw [pow_add δ, pow_mul, Zsqrtd.re_mul]
  convert (hA.mul (Int.ModEq.refl (δ ^ a).re)).add
    (((Int.ModEq.refl (-2)).mul hB).mul (Int.ModEq.refl (δ ^ a).im)) using 1
  ring

private theorem real_period_eight (n : ℕ) :
    (δ ^ n).re ≡ (δ ^ (n % 8)).re [ZMOD 8] := by
  obtain ⟨hA, hB⟩ := linear_power (δ ^ 8) 8 8 2 7 (by decide) (by decide) (by decide) (n / 8)
  have hA1 : ((δ ^ 8) ^ (n / 8)).re ≡ 1 [ZMOD 8] := hA.trans (by
    rw [Int.modEq_iff_dvd]
    exact ⟨-2 * (n / 8 : ℕ), by ring⟩)
  have hB0 : ((δ ^ 8) ^ (n / 8)).im ≡ 0 [ZMOD 8] := hB.trans (by
    rw [Int.modEq_iff_dvd]
    exact ⟨-7 * (n / 8 : ℕ), by ring⟩)
  conv_lhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add δ, pow_mul, Zsqrtd.re_mul]
  simpa only [one_mul, mul_zero, zero_mul, add_zero] using
    (hA1.mul (Int.ModEq.refl (δ ^ (n % 8)).re)).add
      (((Int.ModEq.refl (-2)).mul hB0).mul (Int.ModEq.refl (δ ^ (n % 8)).im))

private theorem rigid_real (n a : ℕ) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 5)
    (hle : a ≤ n) (h4 : 4 ∣ n - a) (h8 : a = 1 ∨ a = 5 → 8 ∣ n - a)
    (hr : (δ ^ n).re = (δ ^ a).re) : n = a := by
  by_contra hne
  obtain ⟨k, m, hm, hd⟩ := Nat.exists_eq_two_pow_mul_odd (show n - a ≠ 0 by omega)
  obtain ⟨j, hj⟩ := hm
  have hjZ : (m : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
  obtain ⟨q, hq⟩ := h4
  have hk : 2 ≤ k := by
    by_contra h
    interval_cases k <;> norm_num at hd <;> omega
  have hn : n = 2 ^ k * m + a := by omega
  rcases eq_or_lt_of_le hk with rfl | hk
  · have ha02 : a = 0 ∨ a = 2 := by
      rcases ha with h | h | h | h
      · exact Or.inl h
      · obtain ⟨s, hs⟩ := h8 (Or.inl h); norm_num at hd; omega
      · exact Or.inr h
      · obtain ⟨s, hs⟩ := h8 (Or.inr h); norm_num at hd; omega
    obtain ⟨hA, hB⟩ := linear_power (δ ^ 4) 16 4 (-2) (-1)
      (by decide) (by decide) (by decide) m
    have hh : (δ ^ n).re ≡ (δ ^ a).re +
        (-8 * (δ ^ a).re + 8 * (δ ^ a).im) * (m : ℤ) [ZMOD 16] := by
      rw [hn, pow_add, pow_mul, Zsqrtd.re_mul]
      convert (hA.mul (Int.ModEq.refl (δ ^ a).re)).add
        (((Int.ModEq.refl (-2)).mul hB).mul (Int.ModEq.refl (δ ^ a).im)) using 1
      ring
    rw [hr, Int.modEq_iff_dvd] at hh
    obtain ⟨t, ht⟩ := hh
    rcases ha02 with rfl | rfl
    · change 1 + (-8 * 1 + 8 * 0) * (m : ℤ) - 1 = 16 * t at ht
      omega
    · change -1 + (-8 * -1 + 8 * 2) * (m : ℤ) - -1 = 16 * t at ht
      omega
  · have hh := shifted_real k (by omega) m a
    rw [← hn, hr, Int.modEq_iff_dvd] at hh
    have hdvd : (8 * (2 : ℤ) ^ k) ∣
        ((2 * (δ ^ a).re - 14 * (δ ^ a).im) * (m : ℤ)) * 2 ^ k := by
      convert hh using 1
      · norm_num [pow_add]; ring
      · ring
    have h8dvd : (8 : ℤ) ∣ (2 * (δ ^ a).re - 14 * (δ ^ a).im) * (m : ℤ) :=
      (mul_dvd_mul_iff_right (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0))).mp hdvd
    obtain ⟨t, ht⟩ := h8dvd
    rcases ha with rfl | rfl | rfl | rfl
    · change (2 * 1 - 14 * 0) * (m : ℤ) = 8 * t at ht
      omega
    · change (2 * 1 - 14 * 1) * (m : ℤ) = 8 * t at ht
      omega
    · change (2 * -1 - 14 * 2) * (m : ℤ) = 8 * t at ht
      omega
    · change (2 * 1 - 14 * -11) * (m : ℤ) = 8 * t at ht
      omega

private theorem real_eq_one_or_neg_one (n : ℕ)
    (h : (δ ^ n).re = 1 ∨ (δ ^ n).re = -1) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 := by
  have hp := real_period_eight n
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by decide)
  rcases h with h | h
  · rw [h] at hp
    have ht : ∀ r : Fin 8, (δ ^ r.val).re ≡ 1 [ZMOD 8] →
        r.val = 0 ∨ r.val = 1 ∨ r.val = 4 ∨ r.val = 5 := by decide
    rcases ht ⟨n % 8, hlt⟩ hp.symm with h0 | h1 | h4 | h5
    · dsimp only at h0
      left
      apply rigid_real n 0 (Or.inl rfl) (by omega) (by omega) (by omega)
      simpa using h
    · dsimp only at h1
      right; left
      apply rigid_real n 1 (Or.inr (Or.inl rfl)) (by omega) (by omega) (by omega)
      simpa using h
    · dsimp only at h4
      left
      apply rigid_real n 0 (Or.inl rfl) (by omega) (by omega) (by omega)
      simpa using h
    · dsimp only at h5
      right; right; right
      apply rigid_real n 5 (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega) (by omega)
      exact h
  · rw [h] at hp
    have ht : ∀ r : Fin 8, (δ ^ r.val).re ≡ -1 [ZMOD 8] → r.val = 2 ∨ r.val = 6 := by decide
    rcases ht ⟨n % 8, hlt⟩ hp.symm with h2 | h6 <;> right <;> right <;> left
    all_goals
      dsimp only at *
      apply rigid_real n 2 (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) (by omega)
      exact h

private theorem norm_solution_real (x y : ℕ) (h : 2 * x ^ 2 + 1 = 3 ^ y) (hy : y ≠ 0) :
    (δ ^ y).re = 1 ∨ (δ ^ y).re = -1 := by
  let α : ℤ√(-2 : ℤ) := ⟨1, x⟩
  have hnorm : α.norm = (3 : ℤ) ^ y := by
    have hZ : 2 * (x : ℤ) ^ 2 + 1 = 3 ^ y := by exact_mod_cast h
    change 1 * 1 - -2 * (x : ℤ) * (x : ℤ) = 3 ^ y
    nlinarith
  have hcop : IsCoprime α (star α) := by
    apply EuclideanDomain.isCoprime_of_dvd
    · rintro ⟨h0, _⟩
      have hh := congrArg Zsqrtd.re h0
      norm_num [α] at hh
    · intro z hz _ hzα hzβ
      have hsum : α + star α = 2 := by ext <;> simp [α]
      have hdz : z ∣ (2 : ℤ√(-2 : ℤ)) := hsum ▸ dvd_add hzα hzβ
      have h4 := Zsqrtd.natAbs_norm_dvd_of_dvd hdz
      have h3 := Zsqrtd.natAbs_norm_dvd_of_dvd hzα
      have hnorm2 : (Zsqrtd.norm (2 : ℤ√(-2 : ℤ))).natAbs = 4 := by decide
      rw [hnorm2] at h4
      rw [hnorm, Int.natAbs_pow] at h3
      norm_num at h3
      have hg : Nat.Coprime 4 (3 ^ y) := (by decide : Nat.Coprime 4 3).pow_right y
      have hunit : z.norm.natAbs = 1 := Nat.dvd_one.mp (by
        simpa only [hg.gcd_eq_one] using Nat.dvd_gcd h4 h3)
      exact hz (Zsqrtd.norm_eq_one_iff.mp hunit)
  have hprod : α * star α = (3 : ℤ√(-2 : ℤ)) ^ y := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
    norm_cast
  obtain ⟨γ, hγ⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hnγ : γ.norm = 3 := by
    have heq := Zsqrtd.norm_eq_of_associated (by decide : (-2 : ℤ) ≤ 0) hγ
    rw [Zsqrtd.norm_pow, hnorm] at heq
    have heqN := congrArg Int.natAbs heq
    simp only [Int.natAbs_pow] at heqN
    have hnN : γ.norm.natAbs = 3 := Nat.pow_left_injective hy heqN
    have hnonneg := Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) γ
    simpa only [hnN, Nat.cast_ofNat] using (Int.natAbs_of_nonneg hnonneg).symm
  have hcases : γ = δ ∨ γ = star δ ∨ γ = -δ ∨ γ = -(star δ) := by
    obtain ⟨a, b⟩ := γ
    change a * a - -2 * b * b = 3 at hnγ
    have haL : -2 ≤ a := by
      by_contra hc
      have : a ≤ -3 := by omega
      nlinarith [sq_nonneg b]
    have haU : a ≤ 2 := by
      by_contra hc
      have : 3 ≤ a := by omega
      nlinarith [sq_nonneg b]
    have hbL : -1 ≤ b := by
      by_contra hc
      have : b ≤ -2 := by omega
      nlinarith [sq_nonneg a]
    have hbU : b ≤ 1 := by
      by_contra hc
      have : 2 ≤ b := by omega
      nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at hnγ
    all_goals decide
  obtain ⟨u, hu⟩ := hγ
  have huval : (u : ℤ√(-2 : ℤ)) = 1 ∨ (u : ℤ√(-2 : ℤ)) = -1 :=
    (Zsqrtd.NegTwo.zsqrtd_neg_two_isUnit_iff _).mp u.isUnit
  have hr : (γ ^ y).re = 1 ∨ (γ ^ y).re = -1 := by
    have hre := congrArg Zsqrtd.re hu
    rcases huval with h1 | h1 <;> rw [h1] at hre <;>
      simp only [mul_one, mul_neg_one, Zsqrtd.re_neg] at hre <;>
      change _ = (1 : ℤ) at hre <;> omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hr
  · simpa only [← star_pow, Zsqrtd.re_star] using hr
  · rcases Nat.even_or_odd y with he | ho
    · simpa only [he.neg_pow] using hr
    · simp only [ho.neg_pow, Zsqrtd.re_neg] at hr
      omega
  · rcases Nat.even_or_odd y with he | ho
    · simpa only [he.neg_pow, ← star_pow, Zsqrtd.re_star] using hr
    · simp only [ho.neg_pow, ← star_pow, Zsqrtd.re_neg, Zsqrtd.re_star] at hr
      omega

@[expose] public section

/-- **Solutions of $2x^2 + 1 = 3^y$.** For natural numbers $x, y$, we have $2x^2 + 1 = 3^y$ if and
only if $(x, y)$ is $(0, 0)$, $(1, 1)$, $(2, 2)$ or $(11, 5)$.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Lemma 9. -/
public theorem two_mul_sq_add_one_eq_three_pow_iff (x y : ℕ) :
    2 * x ^ 2 + 1 = 3 ^ y ↔
      (x, y) = (0, 0) ∨ (x, y) = (1, 1) ∨ (x, y) = (2, 2) ∨ (x, y) = (11, 5) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have hx : x = 0 := by nlinarith [h]
      subst x
      exact Or.inl rfl
    · have he := real_eq_one_or_neg_one y (norm_solution_real x y h hy.ne')
      rcases he with h0 | rfl | rfl | rfl
      · omega
      · have hx : x = 1 := by norm_num at h; nlinarith
        subst x
        exact Or.inr (Or.inl rfl)
      · have hx : x = 2 := by norm_num at h; nlinarith
        subst x
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hx : x = 11 := by norm_num at h; nlinarith
        subst x
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end

end MetaMathlibExt
